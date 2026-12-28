import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range378Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range378Table : List Erdos1011PriceWitness := [
  ⟨378, 2, 6, 2, 40⟩,
  ⟨378, 8, 6, 4, 42⟩,
  ⟨378, 10, 6, 4, 66⟩,
  ⟨378, 16, 6, 4, 42⟩,
  ⟨378, 18, 6, 4, 66⟩,
  ⟨378, 32, 6, 6, 42⟩,
  ⟨378, 34, 6, 6, 66⟩,
  ⟨378, 40, 6, 6, 68⟩,
  ⟨378, 42, 4, 6, 82⟩,
  ⟨378, 48, 6, 6, 68⟩,
  ⟨378, 50, 4, 6, 82⟩,
  ⟨378, 64, 6, 6, 42⟩,
  ⟨378, 66, 6, 6, 66⟩,
  ⟨378, 72, 6, 6, 68⟩,
  ⟨378, 74, 4, 6, 82⟩,
  ⟨378, 80, 6, 6, 68⟩,
  ⟨378, 82, 4, 6, 82⟩,
  ⟨378, 96, 4, 8, 62⟩,
  ⟨378, 98, 4, 8, 74⟩,
  ⟨378, 104, 4, 8, 72⟩,
  ⟨378, 106, 4, 8, 76⟩,
  ⟨378, 112, 4, 8, 72⟩,
  ⟨378, 114, 4, 8, 76⟩,
  ⟨378, 256, 6, 6, 42⟩,
  ⟨378, 258, 6, 6, 66⟩,
  ⟨378, 264, 6, 6, 68⟩,
  ⟨378, 266, 4, 6, 82⟩,
  ⟨378, 272, 6, 6, 68⟩,
  ⟨378, 274, 4, 6, 82⟩,
  ⟨378, 288, 4, 8, 62⟩,
  ⟨378, 290, 4, 8, 74⟩,
  ⟨378, 296, 4, 8, 72⟩,
  ⟨378, 298, 4, 8, 76⟩,
  ⟨378, 304, 4, 8, 72⟩,
  ⟨378, 306, 4, 8, 76⟩,
  ⟨378, 320, 4, 8, 62⟩,
  ⟨378, 322, 4, 8, 74⟩,
  ⟨378, 328, 4, 8, 72⟩,
  ⟨378, 330, 4, 8, 76⟩,
  ⟨378, 336, 4, 8, 72⟩,
  ⟨378, 338, 4, 8, 76⟩,
  ⟨378, 352, 3, 8, 62⟩,
  ⟨378, 354, 0, 8, 64⟩,
  ⟨378, 360, 2, 8, 60⟩,
  ⟨378, 368, 2, 8, 60⟩]

theorem erdos1011PriceS9A4L5Range378Keys : erdos1011PriceS9A4L5Range378Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range378Domain 378 1 := by decide +kernel

theorem erdos1011PriceS9A4L5Range378Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range378Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range378 {R J : Nat}
    (hR : 378 ≤ R ∧ R < 379) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range378Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range378Keys erdos1011PriceS9A4L5Range378Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range378
