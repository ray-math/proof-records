import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range245Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range245Table : List Erdos1011PriceWitness := [
  ⟨245, 1, 6, 2, 38⟩,
  ⟨245, 4, 6, 2, 38⟩,
  ⟨245, 5, 6, 4, 60⟩,
  ⟨245, 16, 6, 4, 40⟩,
  ⟨245, 17, 6, 4, 62⟩,
  ⟨245, 20, 6, 4, 64⟩,
  ⟨245, 21, 4, 4, 76⟩,
  ⟨245, 32, 6, 6, 40⟩,
  ⟨245, 33, 4, 6, 60⟩,
  ⟨245, 36, 4, 6, 60⟩,
  ⟨245, 37, 4, 6, 70⟩,
  ⟨245, 64, 6, 6, 40⟩,
  ⟨245, 65, 4, 6, 60⟩,
  ⟨245, 68, 4, 6, 60⟩,
  ⟨245, 69, 4, 6, 70⟩,
  ⟨245, 80, 4, 6, 60⟩,
  ⟨245, 81, 4, 6, 70⟩,
  ⟨245, 84, 4, 6, 72⟩,
  ⟨245, 85, 4, 6, 76⟩,
  ⟨245, 128, 6, 4, 40⟩,
  ⟨245, 129, 6, 4, 64⟩,
  ⟨245, 132, 6, 4, 62⟩,
  ⟨245, 133, 4, 4, 76⟩,
  ⟨245, 144, 4, 6, 64⟩,
  ⟨245, 145, 4, 6, 74⟩,
  ⟨245, 148, 4, 6, 74⟩,
  ⟨245, 149, 4, 6, 78⟩,
  ⟨245, 160, 4, 6, 60⟩,
  ⟨245, 161, 4, 6, 72⟩,
  ⟨245, 164, 4, 6, 70⟩,
  ⟨245, 165, 4, 6, 76⟩,
  ⟨246, 2, 4, 4, 36⟩,
  ⟨246, 4, 6, 4, 34⟩,
  ⟨246, 16, 6, 4, 34⟩,
  ⟨246, 18, 4, 4, 54⟩,
  ⟨246, 20, 4, 4, 56⟩,
  ⟨246, 32, 4, 6, 34⟩,
  ⟨246, 34, 4, 6, 52⟩,
  ⟨246, 36, 4, 6, 52⟩,
  ⟨246, 64, 4, 6, 34⟩,
  ⟨246, 66, 4, 6, 52⟩,
  ⟨246, 68, 4, 6, 52⟩,
  ⟨246, 80, 4, 6, 52⟩,
  ⟨246, 82, 4, 6, 64⟩,
  ⟨246, 84, 4, 6, 66⟩,
  ⟨246, 128, 4, 4, 36⟩,
  ⟨246, 130, 4, 6, 52⟩,
  ⟨246, 132, 4, 4, 54⟩,
  ⟨246, 144, 4, 4, 54⟩,
  ⟨246, 146, 4, 6, 62⟩,
  ⟨246, 148, 4, 6, 66⟩,
  ⟨246, 160, 4, 6, 52⟩,
  ⟨246, 162, 3, 6, 64⟩,
  ⟨246, 164, 4, 6, 64⟩]

theorem erdos1011PriceS9A4L9Range245Keys : erdos1011PriceS9A4L9Range245Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range245Domain 245 2 := by decide +kernel

theorem erdos1011PriceS9A4L9Range245Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range245Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range245 {R J : Nat}
    (hR : 245 ≤ R ∧ R < 247) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range245Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range245Keys erdos1011PriceS9A4L9Range245Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range245
