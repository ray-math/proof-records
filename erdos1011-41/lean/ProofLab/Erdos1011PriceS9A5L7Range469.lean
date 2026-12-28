import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range469Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range469Table : List Erdos1011PriceWitness := [
  ⟨469, 1, 6, 4, 40⟩,
  ⟨469, 4, 6, 2, 38⟩,
  ⟨469, 5, 6, 4, 64⟩,
  ⟨469, 16, 6, 2, 38⟩,
  ⟨469, 17, 6, 4, 62⟩,
  ⟨469, 20, 6, 4, 60⟩,
  ⟨469, 21, 5, 4, 76⟩,
  ⟨469, 64, 6, 4, 40⟩,
  ⟨469, 68, 6, 4, 62⟩,
  ⟨469, 80, 6, 4, 64⟩,
  ⟨469, 84, 5, 4, 76⟩,
  ⟨469, 128, 6, 6, 40⟩,
  ⟨469, 129, 4, 6, 60⟩,
  ⟨469, 132, 4, 6, 60⟩,
  ⟨469, 133, 4, 6, 72⟩,
  ⟨469, 144, 4, 6, 60⟩,
  ⟨469, 145, 4, 6, 70⟩,
  ⟨469, 148, 4, 6, 70⟩,
  ⟨469, 149, 4, 6, 76⟩,
  ⟨469, 192, 4, 6, 60⟩,
  ⟨469, 196, 4, 6, 70⟩,
  ⟨469, 208, 4, 6, 72⟩,
  ⟨469, 212, 4, 6, 76⟩,
  ⟨469, 256, 6, 6, 40⟩,
  ⟨469, 257, 4, 6, 60⟩,
  ⟨469, 260, 4, 6, 60⟩,
  ⟨469, 261, 4, 6, 72⟩,
  ⟨469, 272, 4, 6, 60⟩,
  ⟨469, 273, 4, 6, 70⟩,
  ⟨469, 276, 4, 6, 70⟩,
  ⟨469, 277, 4, 6, 76⟩,
  ⟨469, 320, 4, 6, 60⟩,
  ⟨469, 324, 4, 6, 70⟩,
  ⟨469, 336, 4, 6, 72⟩,
  ⟨469, 340, 4, 6, 76⟩,
  ⟨469, 384, 3, 8, 54⟩,
  ⟨469, 385, 2, 8, 60⟩,
  ⟨469, 388, 2, 8, 64⟩,
  ⟨469, 389, 2, 8, 66⟩,
  ⟨469, 400, 2, 8, 64⟩,
  ⟨469, 401, 2, 8, 62⟩,
  ⟨469, 404, 2, 8, 66⟩,
  ⟨469, 405, 0, 10, 66⟩,
  ⟨469, 448, 2, 8, 60⟩,
  ⟨469, 452, 2, 8, 62⟩,
  ⟨469, 464, 2, 8, 66⟩,
  ⟨469, 468, 0, 10, 66⟩]

theorem erdos1011PriceS9A5L7Range469Keys : erdos1011PriceS9A5L7Range469Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range469Domain 469 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range469Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range469Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range469 {R J : Nat}
    (hR : 469 ≤ R ∧ R < 470) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range469Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range469Keys erdos1011PriceS9A5L7Range469Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range469
