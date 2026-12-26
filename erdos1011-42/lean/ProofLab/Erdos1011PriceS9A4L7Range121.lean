import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range121Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range121Table : List Erdos1011PriceWitness := [
  ⟨121, 1, 8, 6, 40⟩,
  ⟨121, 8, 8, 6, 40⟩,
  ⟨121, 9, 6, 8, 64⟩,
  ⟨121, 16, 8, 8, 40⟩,
  ⟨121, 17, 6, 8, 62⟩,
  ⟨121, 32, 8, 8, 40⟩,
  ⟨121, 33, 6, 8, 62⟩,
  ⟨121, 40, 6, 8, 62⟩,
  ⟨121, 41, 6, 8, 68⟩,
  ⟨121, 64, 8, 8, 40⟩,
  ⟨121, 72, 6, 8, 62⟩,
  ⟨121, 80, 6, 8, 60⟩,
  ⟨122, 2, 8, 4, 38⟩,
  ⟨122, 8, 8, 6, 40⟩,
  ⟨122, 10, 8, 6, 64⟩,
  ⟨122, 16, 8, 8, 40⟩,
  ⟨122, 18, 6, 8, 64⟩,
  ⟨122, 32, 8, 8, 40⟩,
  ⟨122, 34, 6, 8, 64⟩,
  ⟨122, 40, 6, 8, 62⟩,
  ⟨122, 42, 6, 8, 70⟩,
  ⟨122, 64, 8, 6, 40⟩,
  ⟨122, 66, 8, 6, 64⟩,
  ⟨122, 72, 8, 8, 64⟩,
  ⟨122, 74, 8, 8, 72⟩,
  ⟨122, 80, 6, 8, 62⟩,
  ⟨122, 82, 6, 8, 70⟩,
  ⟨123, 1, 6, 6, 44⟩,
  ⟨123, 2, 6, 4, 44⟩,
  ⟨123, 8, 6, 4, 44⟩,
  ⟨123, 9, 6, 6, 70⟩,
  ⟨123, 10, 6, 6, 70⟩,
  ⟨123, 16, 6, 6, 44⟩,
  ⟨123, 17, 6, 8, 68⟩,
  ⟨123, 18, 6, 6, 70⟩,
  ⟨123, 32, 6, 6, 44⟩,
  ⟨123, 33, 6, 8, 68⟩,
  ⟨123, 34, 6, 6, 70⟩,
  ⟨123, 40, 6, 6, 70⟩,
  ⟨123, 41, 4, 8, 82⟩,
  ⟨123, 42, 6, 8, 84⟩,
  ⟨123, 64, 6, 6, 44⟩,
  ⟨123, 66, 6, 6, 70⟩,
  ⟨123, 72, 6, 6, 70⟩,
  ⟨123, 74, 6, 8, 84⟩,
  ⟨123, 80, 6, 8, 68⟩,
  ⟨123, 82, 4, 8, 82⟩,
  ⟨124, 4, 8, 6, 40⟩,
  ⟨124, 8, 8, 8, 40⟩,
  ⟨124, 16, 8, 8, 40⟩,
  ⟨124, 20, 6, 8, 62⟩,
  ⟨124, 32, 8, 8, 40⟩,
  ⟨124, 36, 6, 8, 62⟩,
  ⟨124, 40, 6, 8, 60⟩,
  ⟨124, 64, 8, 6, 40⟩,
  ⟨124, 68, 6, 8, 64⟩,
  ⟨124, 72, 6, 8, 62⟩,
  ⟨124, 80, 6, 8, 62⟩,
  ⟨124, 84, 6, 8, 68⟩,
  ⟨125, 1, 6, 4, 44⟩,
  ⟨125, 4, 6, 4, 44⟩,
  ⟨125, 5, 6, 6, 70⟩,
  ⟨125, 8, 6, 6, 44⟩,
  ⟨125, 9, 6, 6, 70⟩,
  ⟨125, 16, 6, 6, 44⟩,
  ⟨125, 17, 6, 6, 70⟩,
  ⟨125, 20, 6, 6, 70⟩,
  ⟨125, 21, 6, 8, 84⟩,
  ⟨125, 32, 6, 6, 44⟩,
  ⟨125, 33, 6, 6, 70⟩,
  ⟨125, 36, 6, 6, 70⟩,
  ⟨125, 37, 6, 8, 84⟩,
  ⟨125, 40, 6, 8, 68⟩,
  ⟨125, 41, 4, 8, 82⟩,
  ⟨125, 64, 6, 6, 44⟩,
  ⟨125, 68, 6, 6, 70⟩,
  ⟨125, 72, 6, 8, 68⟩,
  ⟨125, 80, 6, 8, 68⟩,
  ⟨125, 84, 4, 8, 82⟩]

theorem erdos1011PriceS9A4L7Range121Keys : erdos1011PriceS9A4L7Range121Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range121Domain 121 5 := by decide +kernel

theorem erdos1011PriceS9A4L7Range121Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range121Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range121 {R J : Nat}
    (hR : 121 ≤ R ∧ R < 126) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range121Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range121Keys erdos1011PriceS9A4L7Range121Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range121
