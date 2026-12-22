
import PrimeNumberTheoremAnd.Consequences
import PrimeNumberTheoremAnd.GeneralMeromorphic
import PrimeNumberTheoremAnd.HadamardFactorization
import PrimeNumberTheoremAnd.HoffsteinLockhart
import PrimeNumberTheoremAnd.IwaniecKowalskiCh1
import PrimeNumberTheoremAnd.LaplaceInversion
import Mathlib.MeasureTheory.Integral.IntegrableOn
import PrimeNumberTheoremAnd.MediumPNT
import PrimeNumberTheoremAnd.MellinCalculus
import PrimeNumberTheoremAnd.PerronFormula
import PrimeNumberTheoremAnd.Rectangle
import PrimeNumberTheoremAnd.ResidueCalcOnRectangles
import PrimeNumberTheoremAnd.SmoothExistence
import PrimeNumberTheoremAnd.StrongPNT
import PrimeNumberTheoremAnd.ZetaBounds

/-! The axiom checks live in this file because it is not a `module`. Inside a `module`,
`#print axioms` reports imported private theorems as axioms. -/

/-- info: 'MediumPNT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MediumPNT

/-- info: 'StrongPNT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms StrongPNT
