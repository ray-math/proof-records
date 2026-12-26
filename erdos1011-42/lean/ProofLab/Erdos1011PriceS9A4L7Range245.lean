import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range245Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range245Table : List Erdos1011PriceWitness := [
  ⟨245, 1, 6, 4, 42⟩,
  ⟨245, 4, 6, 2, 40⟩,
  ⟨245, 5, 6, 4, 66⟩,
  ⟨245, 16, 6, 4, 42⟩,
  ⟨245, 17, 6, 6, 66⟩,
  ⟨245, 20, 6, 4, 66⟩,
  ⟨245, 21, 6, 6, 80⟩,
  ⟨245, 32, 6, 6, 42⟩,
  ⟨245, 33, 6, 6, 68⟩,
  ⟨245, 36, 6, 6, 66⟩,
  ⟨245, 37, 4, 6, 82⟩,
  ⟨245, 64, 6, 6, 42⟩,
  ⟨245, 68, 6, 6, 66⟩,
  ⟨245, 80, 6, 6, 68⟩,
  ⟨245, 84, 4, 6, 82⟩,
  ⟨245, 128, 6, 6, 42⟩,
  ⟨245, 129, 6, 6, 68⟩,
  ⟨245, 132, 6, 6, 66⟩,
  ⟨245, 133, 4, 6, 82⟩,
  ⟨245, 144, 6, 6, 68⟩,
  ⟨245, 145, 4, 8, 80⟩,
  ⟨245, 148, 4, 6, 82⟩,
  ⟨245, 149, 4, 8, 84⟩,
  ⟨245, 160, 4, 8, 62⟩,
  ⟨245, 161, 4, 8, 72⟩,
  ⟨245, 164, 4, 8, 74⟩,
  ⟨245, 165, 4, 8, 76⟩,
  ⟨245, 192, 4, 8, 62⟩,
  ⟨245, 196, 4, 8, 74⟩,
  ⟨245, 208, 4, 8, 72⟩,
  ⟨245, 212, 4, 8, 76⟩,
  ⟨246, 2, 6, 4, 40⟩,
  ⟨246, 4, 6, 4, 40⟩,
  ⟨246, 16, 6, 4, 40⟩,
  ⟨246, 18, 6, 6, 64⟩,
  ⟨246, 20, 6, 6, 66⟩,
  ⟨246, 32, 6, 6, 40⟩,
  ⟨246, 34, 4, 6, 64⟩,
  ⟨246, 36, 4, 6, 64⟩,
  ⟨246, 64, 6, 4, 40⟩,
  ⟨246, 66, 6, 6, 66⟩,
  ⟨246, 68, 6, 6, 64⟩,
  ⟨246, 80, 6, 6, 64⟩,
  ⟨246, 82, 4, 6, 80⟩,
  ⟨246, 84, 4, 6, 80⟩,
  ⟨246, 128, 6, 6, 40⟩,
  ⟨246, 130, 4, 6, 64⟩,
  ⟨246, 132, 4, 6, 64⟩,
  ⟨246, 144, 4, 6, 64⟩,
  ⟨246, 146, 4, 8, 74⟩,
  ⟨246, 148, 4, 8, 74⟩,
  ⟨246, 160, 4, 8, 56⟩,
  ⟨246, 162, 4, 8, 66⟩,
  ⟨246, 164, 4, 8, 66⟩,
  ⟨246, 192, 4, 6, 64⟩,
  ⟨246, 194, 4, 8, 74⟩,
  ⟨246, 196, 4, 8, 74⟩,
  ⟨246, 208, 4, 8, 74⟩,
  ⟨246, 210, 4, 8, 76⟩,
  ⟨246, 212, 4, 8, 76⟩]

theorem erdos1011PriceS9A4L7Range245Keys : erdos1011PriceS9A4L7Range245Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range245Domain 245 2 := by decide +kernel

theorem erdos1011PriceS9A4L7Range245Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range245Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range245 {R J : Nat}
    (hR : 245 ≤ R ∧ R < 247) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range245Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range245Keys erdos1011PriceS9A4L7Range245Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range245
