import ZInQKernel.Hypotheses.JHeight

/-!
# The six-contact forms for the abc bound

The degree-twelve identity uses the same contact form and quadratic
as the Hauptmodul calculation. The cancellation bound reuses its
two polynomial certificates.
-/

namespace ZInQ.JHeight

/-- The binary sextic completing the six-contact sum of squares. -/
def Lh (a b : ℤ) : ℤ :=
  (a ^ 2 - 60 * a * b - 1800 * b ^ 2) *
    (13 * a ^ 2 + 480 * a * b + 3600 * b ^ 2) *
    (11 * a ^ 2 + 600 * a * b + 7200 * b ^ 2)

theorem six_contact_abc_identity (a b : ℤ) :
    97200 * Fh a b ^ 2 + Lh a b ^ 2 = Gh a b ^ 6 := by
  unfold Fh Lh Gh
  ring

theorem max_abs_sq_le_two_mul_Gh (a b : ℤ) :
    (max |a| |b|) ^ 2 ≤ 2 * Gh a b := by
  have hsq : 13 * (2 * Gh a b - a ^ 2 - b ^ 2) =
      (13 * a + 300 * b) ^ 2 + 3587 * b ^ 2 := by
    unfold Gh
    ring
  have h : a ^ 2 + b ^ 2 ≤ 2 * Gh a b := by
    nlinarith only [hsq, sq_nonneg (13 * a + 300 * b), sq_nonneg b]
  rcases le_total |a| |b| with hab | hba
  · rw [max_eq_right hab, sq_abs]
    nlinarith only [h, sq_nonneg a]
  · rw [max_eq_left hba, sq_abs]
    nlinarith only [h, sq_nonneg b]

/-- The common divisors of the two forms are bounded for a reduced fraction. -/
theorem six_contact_gcd_dvd {a b c : ℤ} (hab : IsCoprime a b)
    (hF : c ∣ Fh a b) (hG : c ∣ Gh a b) :
    c ∣ 3 * 104976000000 := by
  have ha : c ∣ 3 * a ^ 7 := by
    rw [cert_x a b]
    exact dvd_add (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right hG _)
  have hb : c ∣ 104976000000 * b ^ 7 := by
    rw [cert_y a b]
    exact dvd_add (dvd_mul_of_dvd_right hF _) (dvd_mul_of_dvd_right hG _)
  obtain ⟨x, y, hxy⟩ := hab.pow (m := 7) (n := 7)
  have hconst : 3 * 104976000000 =
      (104976000000 * x) * (3 * a ^ 7) + (3 * y) * (104976000000 * b ^ 7) := by
    calc
      3 * 104976000000 = (3 * 104976000000) * (x * a ^ 7 + y * b ^ 7) := by
        rw [hxy, mul_one]
      _ = _ := by ring
  rw [hconst]
  exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)

end ZInQ.JHeight

#print axioms ZInQ.JHeight.six_contact_abc_identity
#print axioms ZInQ.JHeight.max_abs_sq_le_two_mul_Gh
#print axioms ZInQ.JHeight.six_contact_gcd_dvd
