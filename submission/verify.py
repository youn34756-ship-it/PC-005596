"""Independent exact checks of the scalar inequalities in Proof.md, §§2-3."""
from fractions import Fraction as Q
from math import comb, factorial


def coeff(nu, i):
    return Q((-1)**i, 2**(nu+2*i)*factorial(i)*factorial(i+nu))


def value(nu, j):
    return sum(coeff(nu, i)*25**i for i in range(j+1))


def main():
    shifted = [sum(coeff(2, i)*comb(i, j)*25**(i-j)*(-1)**j
                   for i in range(j, 6)) for j in range(6)]
    assert min(shifted) > 0
    mass = sum(coeff(2, i)*Q(5**(2*i+3), 2*i+3) for i in range(6))
    assert mass > Q(63, 50)
    p_lo, p_hi = value(1, 7), value(1, 6)
    k_lo, k_hi = value(2, 5), value(2, 6)
    assert -Q(66, 1000) <= p_lo <= p_hi <= 0
    assert 0 <= k_lo <= k_hi <= Q(2, 1000)
    energy = Q(33, 100)**2 + Q(116, 1000)**2/Q(24, 25)
    assert energy < Q(9, 25)**2
    assert 400 + 25 < 21**2 and 2 < Q(3, 2)**2
    B = Q(9, 125)
    long_history = Q(3, 50) - Q(3, 2)*B
    short_history = -2*B*Q(1, 4)
    lower = 2*(Q(1, 10)+min(long_history, short_history))
    assert lower == Q(13, 125) > Q(1, 10)
    print("K5(25-u) coefficients in u, with polynomial argument z^2:", *shifted)
    print("Integral lower bound:", mass)
    print("P(5) bracket:", p_lo, p_hi)
    print("K(5) bracket:", k_lo, k_hi)
    print("Energy upper bound:", energy)
    print("Force bounds:", long_history, short_history)
    print("Bootstrap improvement:", lower-Q(1, 10))


if __name__ == "__main__":
    main()

