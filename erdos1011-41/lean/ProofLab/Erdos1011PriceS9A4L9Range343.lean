import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range343Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range343Table : List Erdos1011PriceWitness := [
  ⟨343, 1, 6, 6, 40⟩,
  ⟨343, 2, 6, 6, 40⟩,
  ⟨343, 4, 6, 4, 40⟩,
  ⟨343, 5, 4, 6, 60⟩,
  ⟨343, 16, 6, 2, 38⟩,
  ⟨343, 17, 4, 6, 60⟩,
  ⟨343, 18, 4, 6, 60⟩,
  ⟨343, 20, 6, 4, 64⟩,
  ⟨343, 21, 4, 6, 72⟩,
  ⟨343, 64, 6, 2, 38⟩,
  ⟨343, 65, 4, 6, 60⟩,
  ⟨343, 66, 4, 6, 60⟩,
  ⟨343, 68, 6, 4, 62⟩,
  ⟨343, 69, 4, 6, 70⟩,
  ⟨343, 80, 6, 4, 60⟩,
  ⟨343, 81, 4, 6, 70⟩,
  ⟨343, 82, 4, 6, 70⟩,
  ⟨343, 84, 4, 4, 76⟩,
  ⟨343, 85, 4, 6, 76⟩,
  ⟨343, 256, 6, 4, 40⟩,
  ⟨343, 258, 4, 6, 60⟩,
  ⟨343, 260, 4, 6, 64⟩,
  ⟨343, 272, 6, 4, 62⟩,
  ⟨343, 274, 4, 6, 70⟩,
  ⟨343, 276, 4, 6, 74⟩,
  ⟨343, 320, 6, 4, 64⟩,
  ⟨343, 322, 4, 6, 72⟩,
  ⟨343, 324, 4, 6, 74⟩,
  ⟨343, 336, 4, 4, 76⟩,
  ⟨343, 338, 4, 6, 76⟩,
  ⟨343, 340, 4, 6, 78⟩,
  ⟨344, 8, 6, 8, 28⟩,
  ⟨344, 16, 6, 6, 30⟩,
  ⟨344, 64, 6, 4, 30⟩,
  ⟨344, 72, 6, 6, 42⟩,
  ⟨344, 80, 6, 6, 44⟩,
  ⟨344, 256, 6, 6, 30⟩,
  ⟨344, 264, 6, 8, 42⟩,
  ⟨344, 272, 6, 6, 42⟩,
  ⟨344, 320, 6, 6, 42⟩,
  ⟨344, 328, 6, 8, 44⟩,
  ⟨344, 336, 6, 8, 46⟩,
  ⟨345, 1, 6, 6, 34⟩,
  ⟨345, 8, 6, 6, 34⟩,
  ⟨345, 9, 4, 8, 48⟩,
  ⟨345, 16, 6, 6, 34⟩,
  ⟨345, 17, 4, 6, 54⟩,
  ⟨345, 64, 6, 4, 32⟩,
  ⟨345, 65, 6, 6, 52⟩,
  ⟨345, 72, 6, 6, 52⟩,
  ⟨345, 73, 4, 6, 56⟩,
  ⟨345, 80, 6, 6, 52⟩,
  ⟨345, 81, 4, 6, 62⟩,
  ⟨345, 256, 6, 6, 34⟩,
  ⟨345, 264, 4, 6, 54⟩,
  ⟨345, 272, 6, 6, 52⟩,
  ⟨345, 320, 6, 6, 52⟩,
  ⟨345, 328, 4, 6, 62⟩,
  ⟨345, 336, 6, 6, 62⟩]

theorem erdos1011PriceS9A4L9Range343Keys : erdos1011PriceS9A4L9Range343Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range343Domain 343 3 := by decide +kernel

theorem erdos1011PriceS9A4L9Range343Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range343Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range343 {R J : Nat}
    (hR : 343 ≤ R ∧ R < 346) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range343Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range343Keys erdos1011PriceS9A4L9Range343Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range343
