import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range469Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range469Table : List Erdos1011PriceWitness := [
  ⟨469, 1, 6, 4, 42⟩,
  ⟨469, 4, 6, 2, 40⟩,
  ⟨469, 5, 6, 4, 66⟩,
  ⟨469, 16, 6, 4, 42⟩,
  ⟨469, 20, 6, 4, 66⟩,
  ⟨469, 64, 6, 6, 42⟩,
  ⟨469, 65, 6, 6, 68⟩,
  ⟨469, 68, 6, 6, 66⟩,
  ⟨469, 69, 4, 6, 82⟩,
  ⟨469, 80, 6, 6, 68⟩,
  ⟨469, 84, 4, 6, 82⟩,
  ⟨469, 128, 6, 6, 42⟩,
  ⟨469, 129, 6, 6, 68⟩,
  ⟨469, 132, 6, 6, 66⟩,
  ⟨469, 133, 4, 6, 82⟩,
  ⟨469, 144, 6, 6, 68⟩,
  ⟨469, 148, 4, 6, 82⟩,
  ⟨469, 192, 4, 8, 62⟩,
  ⟨469, 193, 4, 8, 72⟩,
  ⟨469, 196, 4, 8, 74⟩,
  ⟨469, 197, 4, 8, 76⟩,
  ⟨469, 208, 4, 8, 72⟩,
  ⟨469, 212, 4, 8, 76⟩,
  ⟨469, 256, 6, 6, 42⟩,
  ⟨469, 257, 6, 6, 68⟩,
  ⟨469, 260, 6, 6, 66⟩,
  ⟨469, 261, 4, 6, 82⟩,
  ⟨469, 272, 6, 6, 68⟩,
  ⟨469, 276, 4, 6, 82⟩,
  ⟨469, 320, 4, 8, 62⟩,
  ⟨469, 321, 4, 8, 72⟩,
  ⟨469, 324, 4, 8, 74⟩,
  ⟨469, 325, 4, 8, 76⟩,
  ⟨469, 336, 4, 8, 72⟩,
  ⟨469, 340, 4, 8, 76⟩,
  ⟨469, 384, 4, 8, 62⟩,
  ⟨469, 385, 4, 8, 72⟩,
  ⟨469, 388, 4, 8, 74⟩,
  ⟨469, 389, 4, 8, 76⟩,
  ⟨469, 400, 4, 8, 72⟩,
  ⟨469, 404, 4, 8, 76⟩,
  ⟨469, 448, 3, 8, 62⟩,
  ⟨469, 449, 2, 8, 60⟩,
  ⟨469, 452, 0, 8, 64⟩,
  ⟨469, 464, 2, 8, 60⟩]

theorem erdos1011PriceS9A4L5Range469Keys : erdos1011PriceS9A4L5Range469Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range469Domain 469 1 := by decide +kernel

theorem erdos1011PriceS9A4L5Range469Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range469Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range469 {R J : Nat}
    (hR : 469 ≤ R ∧ R < 470) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range469Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range469Keys erdos1011PriceS9A4L5Range469Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range469
