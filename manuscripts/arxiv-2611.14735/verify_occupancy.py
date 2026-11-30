"""Bound the limiting multinomial variation variance on [1/64, 400].

Run `python verify_occupancy.py` without optimization flags. Optional integer
arguments STOP START check [max(1/64, START), STOP]. All bounds use integer
arithmetic. A printed numerator B certifies F(t) <= B / 10**9 on the range.
The compact-interval certificate section of global-localization.md proves the bounds used here.
"""
from functools import lru_cache
import sys

UNIT = 2**1200       # Fixed-point scale of probabilities and bounds
GRID = 2**30         # An endpoint z represents the mean z / GRID
THRESHOLD = 105226 * UNIT // 100000


def ceildiv(a, b):
    return -((-a) // b)


def negative_exponential(z):
    """Enclose exp(-z/GRID) via an alternating series and twelve squarings."""
    argden = GRID * 4096
    term_lo = term_hi = total_lo = total_hi = UNIT
    for degree in range(1, 96):
        divisor = argden * degree
        term_lo = term_lo * z // divisor
        term_hi = ceildiv(term_hi * z, divisor)
        if degree % 2:
            total_lo -= term_hi
            total_hi -= term_lo
        else:
            total_lo += term_lo
            total_hi += term_hi
    total_hi += ceildiv(term_hi * z, argden * 96)
    assert total_lo > 0
    for _ in range(12):
        total_lo = total_lo**2 // UNIT
        total_hi = ceildiv(total_hi**2, UNIT)
    return total_lo, total_hi


@lru_cache(maxsize=20)
def point_data(z):
    cutoff = 64 if z <= 16 * GRID else 2 * ceildiv(z, GRID) + 16
    lo, hi = negative_exponential(z)
    mass_lo, mass_hi, g = [lo], [hi], []
    cdf_lo = cdf_hi = 0
    for k in range(cutoff + 1):
        cdf_lo += mass_lo[k]
        cdf_hi += mass_hi[k]
        # g(k,t) = (k-t)(2 Pr[P <= k]-1) + 2t Pr[P=k].
        q = k * GRID - z
        a, b = (2 * cdf_lo - UNIT) * q, (2 * cdf_hi - UNIT) * q
        g.append(((min(a,b) + 2*z*mass_lo[k]) // GRID,
                  ceildiv(max(a,b) + 2*z*mass_hi[k], GRID)))
        mass_lo.append(mass_lo[k] * z // ((k+1)*GRID))
        mass_hi.append(ceildiv(mass_hi[k] * z, (k+1)*GRID))
    same_lo = sum(v*v for v in mass_lo) // UNIT
    neighbor_lo = sum(v*w for v,w in zip(mass_lo, mass_lo[1:])) // UNIT
    mean_lo = 2*z*(same_lo+neighbor_lo) // GRID
    return mass_hi, mean_lo, same_lo, g


def profile_upper(left, right):
    left_mass, center, _, intervals = point_data(left)
    right_mass, _, same_lo, right_intervals = point_data(right)
    assert len(intervals) == len(right_intervals)
    cutoff = len(intervals) - 1
    # No integer inside this interval. Since p_k(t) has its maximum at k,
    # each point mass is bounded by the larger endpoint value.
    assert left == right or (right-1)//GRID == left//GRID
    width = ceildiv((right-left)*UNIT, GRID)
    total = 0
    for k,(lo,hi) in enumerate(intervals):
        deviation = max(abs(lo-center), abs(hi-center)) + width
        total += max(left_mass[k], right_mass[k]) * deviation**2
    # Tail envelope p_k(right)*(k+right+center)^2 has ratio at most 1/2.
    assert 2*right*(cutoff+2)**2 <= GRID*(cutoff+2)*(cutoff+1)**2
    deviation = (cutoff+1)*UNIT + ceildiv(right*UNIT, GRID) + center
    total += 2 * right_mass[cutoff+1] * deviation**2
    return (2*UNIT - center**2*GRID//(right*UNIT) - 4*same_lo**2//UNIT
            + ceildiv(2*total*GRID, left*UNIT**2))


def bisect(left, right):
    bound = profile_upper(left, right)
    if bound < THRESHOLD:
        return 1, bound
    middle = (left+right)//2
    assert left < middle < right
    n_left, b_left = bisect(left, middle)
    n_right, b_right = bisect(middle, right)
    return n_left+n_right, max(b_left,b_right)


def certify(start, stop):
    assert 0 <= start < stop <= 400
    count = highest = 0
    for i in range(start, min(stop,16)):
        n, bound = bisect(max(GRID//64,i*GRID), (i+1)*GRID)
        count += n
        highest = max(highest,bound)
    previous = None
    for j in range(16*max(start,16), 16*stop+1):
        bound = profile_upper(j*GRID//16, j*GRID//16)
        if previous is not None:
            # On t>=16, |F''(t)| < 158/t. The grid spacing is 1/16.
            interpolation = ceildiv(158*UNIT*16, 2048*(j-1))
            interval_bound = max(previous,bound) + interpolation
            assert interval_bound < THRESHOLD
            highest = max(highest,interval_bound)
            count += 1
        previous = bound
    return count, ceildiv(highest*10**9,UNIT)


if __name__ == '__main__':
    if not __debug__:
        sys.exit('Run without -O to enable assertion checks.')
    stop = int(sys.argv[1]) if len(sys.argv)>1 else 400
    start = int(sys.argv[2]) if len(sys.argv)>2 else 0
    intervals, numerator = certify(start,stop)
    print(f'{intervals} intervals, verified upper bound {numerator}/1000000000')
