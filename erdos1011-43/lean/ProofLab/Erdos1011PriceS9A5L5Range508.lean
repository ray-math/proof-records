import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range508Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range508Table : List Erdos1011PriceWitness := [
  ⟨508, 4, 4, 2, 28⟩,
  ⟨508, 8, 4, 4, 28⟩,
  ⟨508, 16, 4, 2, 28⟩,
  ⟨508, 20, 3, 4, 48⟩,
  ⟨508, 32, 4, 4, 28⟩,
  ⟨508, 36, 3, 5, 50⟩,
  ⟨508, 40, 3, 5, 50⟩,
  ⟨508, 48, 3, 5, 50⟩,
  ⟨508, 52, 3, 5, 62⟩,
  ⟨508, 64, 4, 4, 28⟩,
  ⟨508, 68, 3, 5, 50⟩,
  ⟨508, 72, 3, 5, 50⟩,
  ⟨508, 80, 3, 5, 50⟩,
  ⟨508, 84, 3, 5, 62⟩,
  ⟨508, 96, 3, 5, 50⟩,
  ⟨508, 100, 3, 6, 65⟩,
  ⟨508, 104, 3, 7, 65⟩,
  ⟨508, 112, 3, 6, 65⟩,
  ⟨508, 116, 3, 7, 73⟩,
  ⟨508, 128, 4, 4, 28⟩,
  ⟨508, 132, 3, 5, 50⟩,
  ⟨508, 136, 3, 5, 50⟩,
  ⟨508, 144, 3, 5, 50⟩,
  ⟨508, 148, 3, 5, 62⟩,
  ⟨508, 160, 3, 5, 50⟩,
  ⟨508, 164, 3, 6, 65⟩,
  ⟨508, 168, 3, 7, 65⟩,
  ⟨508, 176, 3, 6, 65⟩,
  ⟨508, 180, 3, 7, 73⟩,
  ⟨508, 192, 3, 5, 50⟩,
  ⟨508, 196, 3, 6, 65⟩,
  ⟨508, 200, 3, 7, 65⟩,
  ⟨508, 208, 3, 6, 65⟩,
  ⟨508, 212, 3, 7, 73⟩,
  ⟨508, 224, 3, 7, 65⟩,
  ⟨508, 228, 2, 8, 74⟩,
  ⟨508, 232, 2, 8, 72⟩,
  ⟨508, 240, 2, 8, 74⟩,
  ⟨508, 244, 2, 8, 78⟩,
  ⟨508, 256, 4, 4, 28⟩,
  ⟨508, 260, 3, 5, 50⟩,
  ⟨508, 264, 3, 5, 50⟩,
  ⟨508, 272, 3, 5, 50⟩,
  ⟨508, 276, 3, 5, 62⟩,
  ⟨508, 288, 3, 5, 50⟩,
  ⟨508, 292, 3, 6, 65⟩,
  ⟨508, 296, 3, 7, 65⟩,
  ⟨508, 304, 3, 6, 65⟩,
  ⟨508, 308, 3, 7, 73⟩,
  ⟨508, 320, 3, 5, 50⟩,
  ⟨508, 324, 3, 6, 65⟩,
  ⟨508, 328, 3, 7, 65⟩,
  ⟨508, 336, 3, 6, 65⟩,
  ⟨508, 340, 3, 7, 73⟩,
  ⟨508, 352, 3, 7, 65⟩,
  ⟨508, 356, 2, 8, 74⟩,
  ⟨508, 360, 2, 8, 72⟩,
  ⟨508, 368, 2, 8, 74⟩,
  ⟨508, 372, 2, 8, 78⟩,
  ⟨508, 384, 3, 5, 50⟩,
  ⟨508, 388, 3, 6, 65⟩,
  ⟨508, 392, 3, 7, 65⟩,
  ⟨508, 400, 3, 6, 65⟩,
  ⟨508, 404, 3, 7, 73⟩,
  ⟨508, 416, 3, 7, 65⟩,
  ⟨508, 420, 2, 8, 74⟩,
  ⟨508, 424, 2, 8, 72⟩,
  ⟨508, 432, 2, 8, 74⟩,
  ⟨508, 436, 2, 8, 78⟩,
  ⟨508, 448, 3, 7, 65⟩,
  ⟨508, 452, 2, 8, 74⟩,
  ⟨508, 456, 2, 8, 72⟩,
  ⟨508, 464, 2, 8, 74⟩,
  ⟨508, 468, 2, 8, 78⟩,
  ⟨508, 480, 0, 10, 66⟩,
  ⟨508, 484, 0, 10, 66⟩,
  ⟨508, 488, 0, 10, 66⟩,
  ⟨508, 496, 0, 10, 66⟩]

theorem erdos1011PriceS9A5L5Range508Keys : erdos1011PriceS9A5L5Range508Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range508Domain 508 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range508Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range508Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range508 {R J : Nat}
    (hR : 508 ≤ R ∧ R < 509) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range508Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range508Keys erdos1011PriceS9A5L5Range508Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range508
