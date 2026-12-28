import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range470Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range470Table : List Erdos1011PriceWitness := [
  ⟨470, 2, 6, 4, 42⟩,
  ⟨470, 4, 6, 4, 42⟩,
  ⟨470, 16, 6, 2, 40⟩,
  ⟨470, 18, 6, 4, 66⟩,
  ⟨470, 20, 6, 4, 66⟩,
  ⟨470, 64, 6, 6, 42⟩,
  ⟨470, 66, 6, 6, 68⟩,
  ⟨470, 68, 6, 6, 68⟩,
  ⟨470, 80, 6, 6, 66⟩,
  ⟨470, 82, 4, 6, 82⟩,
  ⟨470, 84, 4, 6, 82⟩,
  ⟨470, 128, 6, 6, 42⟩,
  ⟨470, 130, 6, 6, 68⟩,
  ⟨470, 132, 6, 6, 68⟩,
  ⟨470, 144, 6, 6, 66⟩,
  ⟨470, 146, 4, 6, 82⟩,
  ⟨470, 148, 4, 6, 82⟩,
  ⟨470, 192, 4, 8, 62⟩,
  ⟨470, 194, 4, 8, 72⟩,
  ⟨470, 196, 4, 8, 72⟩,
  ⟨470, 208, 4, 8, 74⟩,
  ⟨470, 210, 4, 8, 76⟩,
  ⟨470, 212, 4, 8, 76⟩,
  ⟨470, 256, 6, 6, 42⟩,
  ⟨470, 258, 6, 6, 68⟩,
  ⟨470, 260, 6, 6, 68⟩,
  ⟨470, 272, 6, 6, 66⟩,
  ⟨470, 274, 4, 6, 82⟩,
  ⟨470, 276, 4, 6, 82⟩,
  ⟨470, 320, 4, 8, 62⟩,
  ⟨470, 322, 4, 8, 72⟩,
  ⟨470, 324, 4, 8, 72⟩,
  ⟨470, 336, 4, 8, 74⟩,
  ⟨470, 338, 4, 8, 76⟩,
  ⟨470, 340, 4, 8, 76⟩,
  ⟨470, 384, 4, 8, 62⟩,
  ⟨470, 386, 4, 8, 72⟩,
  ⟨470, 388, 4, 8, 72⟩,
  ⟨470, 400, 4, 8, 74⟩,
  ⟨470, 402, 4, 8, 76⟩,
  ⟨470, 404, 4, 8, 76⟩,
  ⟨470, 448, 3, 8, 62⟩,
  ⟨470, 450, 2, 8, 60⟩,
  ⟨470, 452, 2, 8, 60⟩,
  ⟨470, 464, 0, 8, 64⟩]

theorem erdos1011PriceS9A4L5Range470Keys : erdos1011PriceS9A4L5Range470Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range470Domain 470 1 := by decide +kernel

theorem erdos1011PriceS9A4L5Range470Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range470Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range470 {R J : Nat}
    (hR : 470 ≤ R ∧ R < 471) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range470Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range470Keys erdos1011PriceS9A4L5Range470Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range470
