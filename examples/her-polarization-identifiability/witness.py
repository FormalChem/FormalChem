"""Recompute the two HER parameter sets with exact fractions from the steady balance."""
from fractions import Fraction


def steady_observables(k_volmer, k_heyrovsky, z):
    """Use equal forward/reverse prefactors for each step, unit Tafel rates and z = exp(u/2)."""
    forward_v, reverse_v = k_volmer * z, k_volmer / z
    forward_h, reverse_h = k_heyrovsky * z, k_heyrovsky / z

    # J_V - J_H - 2 J_T = 0 is linear in h when the two Tafel rates coincide.
    h = (forward_v + reverse_h + 2) / (forward_v + reverse_v + forward_h + reverse_h + 4)
    j_volmer = forward_v * (1 - h) - reverse_v * h
    j_heyrovsky = forward_h * h - reverse_h * (1 - h)
    j_tafel = h**2 - (1 - h)**2
    assert j_volmer - j_heyrovsky - 2 * j_tafel == 0
    return h, j_volmer + j_heyrovsky, j_tafel


def main():
    for z in (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1),
              Fraction(4, 3), Fraction(2), Fraction(4)):
        h, current, flux = steady_observables(4, 1, z)
        assert steady_observables(1, 4, z) == (1 - h, current, -flux)

    original = steady_observables(4, 1, Fraction(2))
    mirror = steady_observables(1, 4, Fraction(2))
    assert original == (Fraction(7, 11), Fraction(30, 11), Fraction(3, 11))
    assert mirror == (Fraction(4, 11), Fraction(30, 11), Fraction(-3, 11))
    critical_error = abs(original[0] - mirror[0]) / 2
    assert critical_error == Fraction(3, 22)
    assert abs(original[0] - Fraction(1, 2)) == abs(mirror[0] - Fraction(1, 2)) == critical_error

    print("At u = log(4): H coverage, reduction-positive current, signed Tafel flux")
    for label, values in (("original", original), ("mirror", mirror)):
        print(label, *values, sep="  ")
    print("Coverage intervals first meet at absolute error", critical_error, "ML")


if __name__ == "__main__":
    main()
