module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Scalar identities in the formal quotient proof of Paper A, Theorem 7.1.
These are polynomial coefficient checks. Formal coordinates, operator descent,
finite trace cyclicity and interpolation require separate arguments. -/
namespace HeunJet
variable {K : Type*} [Field K] [CharZero K]

/-- Coefficients on x^n from the differential expression in the first block. -/
theorem block_entries (a b M n : K) :
    a*n*(n-1) + (1-M)*3*a*n + (1-2*M)*(1-M)*a =
      a*(n+1-M)*(n+1-2*M) ∧
    -(a-b)*n*(n-1) - (1-M)*2*(a-b)*n - (1-2*M)*(1-M)*(a-b)/3
        + (1-4*M^2)*(a-b)/3 =
      -(a-b)*(n*(n+1)-2*M*n+M*(2*M-1)) ∧
    -b*n*(n-1) - (1-M)*b*n = -b*n*(n-M) := by
  constructor
  · ring
  · constructor <;> ring

/-- The spin entries from the anticommutator at N = 2M. -/
theorem spin_entries (a b M n : K) :
    let s := (2*M-1)/2;
    -a*(2*M-1-n)*((n+1-s)+(n-s))/2 = a*(n+1-M)*(n+1-2*M) ∧
    (b-a)*((n-s)^2+s*(s+1)) = -(a-b)*(n*(n+1)-2*M*n+M*(2*M-1)) ∧
    -b*n*((n-1-s)+(n-s))/2 = -b*n*(n-M) := by
  dsimp only
  constructor
  · ring
  · constructor <;> ring

omit [CharZero K] in
/-- The two coefficients across the middle edge vanish. -/
theorem block_boundary (a b M : K) :
    a*((M-1)+1-M)*((M-1)+1-2*M) = 0 ∧ -b*M*(M-M) = 0 := by
  constructor <;> ring

omit [CharZero K] in
/-- Each diagonal and each paired edge product is preserved by reflection. -/
theorem paired_reflection (M n : K) :
    let H := fun x => x*(x+1)-2*M*x+M*(2*M-1)
    let E := fun x => (x+1-M)*(x+1-2*M)*(x+1)*(x+1-M)
    H (2*M-1-n) = H n ∧ E (2*M-2-n) = E n := by
  dsimp only
  constructor <;> ring

theorem cubic_shift (a b x : K) :
    let d := a-b
    let u := d^2/3+a*b
    let v := 2*d^3/27+d*a*b/3
    let X := a*x-d/3
    a^2*(a*x^3-d*x^2-b*x) = X^3-u*X-v ∧ 3*(-d/3)^2-u = -a*b := by
  dsimp only
  constructor <;> ring

/-- Gauge coefficients given h² and h' = 12 X - h². -/
theorem gauge (M X h2 : K) :
    let β := 1/2-M
    (1-2*M)*(1-M)*X - (β*(12*X-h2)+β^2*h2)/4 =
      (1-4*M^2)*(-2*X+h2/4)/4 ∧
    (1+2*β)/2 = 1-M ∧ β*(β-1)/4 = -(1-4*M^2)/16 := by
  dsimp only
  constructor
  · ring
  · constructor <;> ring

/-- Coefficient of w^(n+k-1) in [D_M,A_k]. -/
theorem free_commutator (M n k : K) :
    let D := fun x => x*(x-M)
    let A := fun x => x+(k+1-M)/2
    A n * D (n+k) - D n * A (n-1) =
      (2*k+1)*(D n + D (n+k))/2 - k*(k^2-M^2)/2 := by
  dsimp only
  ring

/-- Coefficient of w^(n+k+l) from a single term c w^l of the potential. -/
theorem potential_commutator (M n k l c : K) :
    let A := fun x => x+(k+1-M)/2
    A n * c - c * A (n+l) = (2*k+1)*(c+c)/2 - (2*k+1+l)*c := by
  dsimp only
  ring

omit [CharZero K] in
/-- Cleared duplication identity. A = 4 P Y and B = 4 P² dY/dX. -/
theorem duplication (X u v : K) :
    let P := X^3-u*X-v
    let Q := 3*X^2-u
    let A := Q^2-8*X*P
    let B := -8*P^2+12*X*P*Q-Q^3
    B^2 = A^3 - 16*u*P^2*A - 64*v*P^3 := by
  dsimp only
  ring

/-- Coefficients of z^(-2) and z^0 in Z'² - 4 (Z³ - uZ - v)
when Z starts with z^(-2) + c1 z² + c2 z⁴. -/
theorem first_integral (u v c1 c2 : K)
    (h1 : 2*(-2)*(2*c1) = 4*(3*c1-u))
    (h2 : 2*(-2)*(4*c2) = 4*(3*c2-v)) :
    c1 = u/5 ∧ c2 = v/7 := by
  constructor
  · linear_combination -h1/20
  · linear_combination -h2/28

end HeunJet

