# Roadmaps needed to finish the migration

Apart from the item below, every fork declaration outside `Unused/` is blueprint glue over
Mathlib and Tau Ceti.

1. **The Laplace transform of the sinc function** (`LaplaceInversion.lean`, 7 declarations):
   `∫₀^∞ e^{−ax} sin x / x dx = arctan(1/a)` and its `a → 0⁺` limit `π/2`. This is offered to
   Mathlib as https://github.com/leanprover-community/mathlib4/pull/46525 "feat: the Laplace
   transform of sin(bt)/t is arctan(b/a)". When it lands, adopt it and delete the file. It needs
   no Tau Ceti roadmap unless that PR is declined.
