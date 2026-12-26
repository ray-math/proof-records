import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range470Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range470Table : List Erdos1011PriceWitness := [
  ⟨470, 2, 6, 4, 40⟩,
  ⟨470, 4, 6, 4, 40⟩,
  ⟨470, 16, 6, 2, 38⟩,
  ⟨470, 18, 6, 4, 62⟩,
  ⟨470, 20, 6, 4, 64⟩,
  ⟨470, 64, 6, 2, 38⟩,
  ⟨470, 66, 6, 4, 64⟩,
  ⟨470, 68, 6, 4, 62⟩,
  ⟨470, 80, 6, 4, 60⟩,
  ⟨470, 82, 5, 4, 76⟩,
  ⟨470, 84, 5, 4, 76⟩,
  ⟨470, 128, 6, 6, 40⟩,
  ⟨470, 130, 4, 6, 60⟩,
  ⟨470, 132, 4, 6, 60⟩,
  ⟨470, 144, 4, 6, 60⟩,
  ⟨470, 146, 4, 6, 70⟩,
  ⟨470, 148, 4, 6, 72⟩,
  ⟨470, 192, 4, 6, 60⟩,
  ⟨470, 194, 4, 6, 72⟩,
  ⟨470, 196, 4, 6, 70⟩,
  ⟨470, 208, 4, 6, 70⟩,
  ⟨470, 210, 4, 6, 76⟩,
  ⟨470, 212, 4, 6, 76⟩,
  ⟨470, 256, 6, 6, 40⟩,
  ⟨470, 258, 4, 6, 60⟩,
  ⟨470, 260, 4, 6, 60⟩,
  ⟨470, 272, 4, 6, 60⟩,
  ⟨470, 274, 4, 6, 70⟩,
  ⟨470, 276, 4, 6, 72⟩,
  ⟨470, 320, 4, 6, 60⟩,
  ⟨470, 322, 4, 6, 72⟩,
  ⟨470, 324, 4, 6, 70⟩,
  ⟨470, 336, 4, 6, 70⟩,
  ⟨470, 338, 4, 6, 76⟩,
  ⟨470, 340, 4, 6, 76⟩,
  ⟨470, 384, 3, 8, 54⟩,
  ⟨470, 386, 2, 8, 60⟩,
  ⟨470, 388, 2, 8, 60⟩,
  ⟨470, 400, 2, 8, 64⟩,
  ⟨470, 402, 2, 8, 62⟩,
  ⟨470, 404, 2, 8, 66⟩,
  ⟨470, 448, 2, 8, 64⟩,
  ⟨470, 450, 2, 8, 66⟩,
  ⟨470, 452, 2, 8, 62⟩,
  ⟨470, 464, 2, 8, 66⟩,
  ⟨470, 466, 0, 10, 66⟩,
  ⟨470, 468, 0, 10, 66⟩]

theorem erdos1011PriceS9A5L7Range470Keys : erdos1011PriceS9A5L7Range470Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range470Domain 470 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range470Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range470Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range470 {R J : Nat}
    (hR : 470 ≤ R ∧ R < 471) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range470Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range470Keys erdos1011PriceS9A5L7Range470Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range470
