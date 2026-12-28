import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange446Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange446Table : List Erdos1011PriceWitness := [
  ⟨446, 2, 4, 2, 38⟩,
  ⟨446, 4, 4, 4, 38⟩,
  ⟨446, 8, 4, 4, 38⟩,
  ⟨446, 10, 4, 4, 60⟩,
  ⟨446, 16, 4, 2, 38⟩,
  ⟨446, 18, 4, 4, 60⟩,
  ⟨446, 20, 4, 4, 60⟩,
  ⟨446, 32, 4, 4, 38⟩,
  ⟨446, 34, 4, 4, 60⟩,
  ⟨446, 36, 4, 6, 60⟩,
  ⟨446, 40, 4, 6, 60⟩,
  ⟨446, 42, 4, 6, 76⟩,
  ⟨446, 48, 4, 4, 60⟩,
  ⟨446, 50, 4, 6, 76⟩,
  ⟨446, 52, 4, 6, 76⟩,
  ⟨446, 128, 4, 4, 38⟩,
  ⟨446, 130, 4, 4, 60⟩,
  ⟨446, 132, 4, 6, 60⟩,
  ⟨446, 136, 4, 6, 60⟩,
  ⟨446, 138, 4, 6, 76⟩,
  ⟨446, 144, 4, 4, 60⟩,
  ⟨446, 146, 4, 6, 76⟩,
  ⟨446, 148, 4, 6, 76⟩,
  ⟨446, 160, 4, 6, 60⟩,
  ⟨446, 162, 4, 6, 76⟩,
  ⟨446, 164, 3, 8, 77⟩,
  ⟨446, 168, 3, 8, 77⟩,
  ⟨446, 170, 3, 8, 87⟩,
  ⟨446, 176, 4, 6, 76⟩,
  ⟨446, 178, 4, 8, 88⟩,
  ⟨446, 180, 3, 8, 87⟩,
  ⟨446, 256, 4, 4, 38⟩,
  ⟨446, 258, 4, 4, 60⟩,
  ⟨446, 260, 4, 6, 60⟩,
  ⟨446, 264, 4, 6, 60⟩,
  ⟨446, 266, 4, 6, 76⟩,
  ⟨446, 272, 4, 4, 60⟩,
  ⟨446, 274, 4, 6, 76⟩,
  ⟨446, 276, 4, 6, 76⟩,
  ⟨446, 288, 4, 6, 60⟩,
  ⟨446, 290, 4, 6, 76⟩,
  ⟨446, 292, 3, 8, 77⟩,
  ⟨446, 296, 3, 8, 77⟩,
  ⟨446, 298, 3, 8, 87⟩,
  ⟨446, 304, 4, 6, 76⟩,
  ⟨446, 306, 4, 8, 88⟩,
  ⟨446, 308, 3, 8, 87⟩,
  ⟨446, 384, 4, 6, 60⟩,
  ⟨446, 386, 4, 6, 76⟩,
  ⟨446, 388, 3, 8, 77⟩,
  ⟨446, 392, 3, 8, 77⟩,
  ⟨446, 394, 3, 8, 87⟩,
  ⟨446, 400, 4, 6, 76⟩,
  ⟨446, 402, 4, 8, 88⟩,
  ⟨446, 404, 3, 8, 87⟩,
  ⟨446, 416, 3, 8, 76⟩,
  ⟨446, 418, 2, 10, 84⟩,
  ⟨446, 420, 2, 10, 82⟩,
  ⟨446, 424, 2, 10, 82⟩,
  ⟨446, 426, 2, 10, 86⟩,
  ⟨446, 432, 2, 10, 84⟩,
  ⟨446, 434, 2, 10, 88⟩,
  ⟨446, 436, 2, 10, 86⟩]

theorem erdos1011PriceS9A6L5EdgeRange446Keys : erdos1011PriceS9A6L5EdgeRange446Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange446Domain 446 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange446Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange446Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange446 {R J : Nat}
    (hR : 446 ≤ R ∧ R < 447) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange446Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange446Keys erdos1011PriceS9A6L5EdgeRange446Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange446
