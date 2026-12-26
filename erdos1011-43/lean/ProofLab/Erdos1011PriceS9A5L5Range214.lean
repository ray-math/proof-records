import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range214Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range214Table : List Erdos1011PriceWitness := [
  ⟨214, 2, 8, 6, 44⟩,
  ⟨214, 4, 8, 6, 44⟩,
  ⟨214, 16, 8, 4, 42⟩,
  ⟨214, 18, 8, 6, 68⟩,
  ⟨214, 20, 8, 6, 68⟩,
  ⟨214, 64, 8, 8, 44⟩,
  ⟨214, 66, 6, 8, 70⟩,
  ⟨214, 68, 6, 8, 70⟩,
  ⟨214, 80, 8, 8, 68⟩,
  ⟨214, 82, 6, 8, 80⟩,
  ⟨214, 84, 6, 8, 80⟩,
  ⟨214, 128, 8, 8, 44⟩,
  ⟨214, 130, 6, 8, 70⟩,
  ⟨214, 132, 6, 8, 70⟩,
  ⟨214, 144, 8, 8, 68⟩,
  ⟨214, 146, 6, 8, 80⟩,
  ⟨214, 148, 6, 8, 80⟩,
  ⟨214, 192, 6, 10, 60⟩,
  ⟨214, 194, 4, 10, 66⟩,
  ⟨214, 196, 4, 10, 66⟩,
  ⟨214, 208, 6, 10, 70⟩,
  ⟨214, 210, 4, 10, 66⟩,
  ⟨214, 212, 4, 10, 66⟩,
  ⟨215, 1, 6, 6, 44⟩,
  ⟨215, 2, 6, 6, 44⟩,
  ⟨215, 4, 6, 4, 44⟩,
  ⟨215, 5, 6, 6, 70⟩,
  ⟨215, 16, 6, 4, 44⟩,
  ⟨215, 18, 6, 6, 70⟩,
  ⟨215, 20, 6, 6, 70⟩,
  ⟨215, 64, 6, 6, 44⟩,
  ⟨215, 65, 6, 8, 70⟩,
  ⟨215, 66, 6, 8, 70⟩,
  ⟨215, 68, 6, 6, 70⟩,
  ⟨215, 69, 5, 8, 86⟩,
  ⟨215, 80, 6, 6, 70⟩,
  ⟨215, 82, 5, 8, 86⟩,
  ⟨215, 84, 6, 8, 86⟩,
  ⟨215, 128, 6, 6, 44⟩,
  ⟨215, 129, 6, 8, 70⟩,
  ⟨215, 130, 6, 8, 70⟩,
  ⟨215, 132, 6, 6, 70⟩,
  ⟨215, 133, 5, 8, 86⟩,
  ⟨215, 144, 6, 6, 70⟩,
  ⟨215, 146, 5, 8, 86⟩,
  ⟨215, 148, 6, 8, 86⟩,
  ⟨215, 192, 6, 8, 70⟩,
  ⟨215, 193, 4, 10, 80⟩,
  ⟨215, 194, 4, 10, 80⟩,
  ⟨215, 196, 4, 8, 86⟩,
  ⟨215, 197, 4, 10, 84⟩,
  ⟨215, 208, 4, 8, 86⟩,
  ⟨215, 210, 4, 10, 84⟩,
  ⟨215, 212, 4, 10, 92⟩,
  ⟨216, 8, 8, 8, 36⟩,
  ⟨216, 16, 8, 8, 36⟩,
  ⟨216, 64, 8, 8, 36⟩,
  ⟨216, 72, 8, 10, 54⟩,
  ⟨216, 80, 8, 10, 54⟩,
  ⟨216, 128, 8, 8, 36⟩,
  ⟨216, 136, 8, 10, 54⟩,
  ⟨216, 144, 8, 10, 54⟩,
  ⟨216, 192, 6, 10, 52⟩,
  ⟨216, 200, 6, 10, 52⟩,
  ⟨216, 208, 6, 10, 52⟩]

theorem erdos1011PriceS9A5L5Range214Keys : erdos1011PriceS9A5L5Range214Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range214Domain 214 3 := by decide +kernel

theorem erdos1011PriceS9A5L5Range214Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range214Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range214 {R J : Nat}
    (hR : 214 ≤ R ∧ R < 217) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range214Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range214Keys erdos1011PriceS9A5L5Range214Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range214
