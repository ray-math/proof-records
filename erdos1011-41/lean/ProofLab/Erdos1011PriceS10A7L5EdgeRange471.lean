import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange471Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange471Table : List Erdos1011PriceWitness := [
  ⟨471, 1, 6, 6, 52⟩,
  ⟨471, 2, 6, 6, 52⟩,
  ⟨471, 4, 6, 4, 52⟩,
  ⟨471, 5, 6, 6, 84⟩,
  ⟨471, 16, 6, 4, 52⟩,
  ⟨471, 18, 6, 6, 84⟩,
  ⟨471, 20, 6, 6, 84⟩,
  ⟨471, 64, 6, 6, 52⟩,
  ⟨471, 65, 6, 8, 84⟩,
  ⟨471, 66, 6, 8, 84⟩,
  ⟨471, 68, 6, 6, 84⟩,
  ⟨471, 69, 6, 8, 106⟩,
  ⟨471, 80, 6, 6, 84⟩,
  ⟨471, 82, 6, 8, 106⟩,
  ⟨471, 84, 6, 8, 106⟩,
  ⟨471, 128, 6, 6, 52⟩,
  ⟨471, 129, 6, 8, 84⟩,
  ⟨471, 130, 6, 8, 84⟩,
  ⟨471, 132, 6, 6, 84⟩,
  ⟨471, 133, 6, 8, 106⟩,
  ⟨471, 144, 6, 6, 84⟩,
  ⟨471, 146, 6, 8, 106⟩,
  ⟨471, 148, 6, 8, 106⟩,
  ⟨471, 192, 6, 8, 84⟩,
  ⟨471, 193, 4, 10, 106⟩,
  ⟨471, 194, 4, 10, 106⟩,
  ⟨471, 196, 6, 8, 106⟩,
  ⟨471, 197, 4, 10, 116⟩,
  ⟨471, 208, 6, 8, 106⟩,
  ⟨471, 210, 4, 10, 116⟩,
  ⟨471, 212, 5, 10, 120⟩,
  ⟨471, 256, 6, 6, 52⟩,
  ⟨471, 257, 6, 8, 84⟩,
  ⟨471, 258, 6, 8, 84⟩,
  ⟨471, 260, 6, 6, 84⟩,
  ⟨471, 261, 6, 8, 106⟩,
  ⟨471, 272, 6, 6, 84⟩,
  ⟨471, 274, 6, 8, 106⟩,
  ⟨471, 276, 6, 8, 106⟩,
  ⟨471, 320, 6, 8, 84⟩,
  ⟨471, 321, 4, 10, 106⟩,
  ⟨471, 322, 4, 10, 106⟩,
  ⟨471, 324, 6, 8, 106⟩,
  ⟨471, 325, 4, 10, 116⟩,
  ⟨471, 336, 6, 8, 106⟩,
  ⟨471, 338, 4, 10, 116⟩,
  ⟨471, 340, 5, 10, 120⟩,
  ⟨471, 384, 6, 8, 84⟩,
  ⟨471, 385, 4, 10, 106⟩,
  ⟨471, 386, 4, 10, 106⟩,
  ⟨471, 388, 6, 8, 106⟩,
  ⟨471, 389, 4, 10, 116⟩,
  ⟨471, 400, 6, 8, 106⟩,
  ⟨471, 402, 4, 10, 116⟩,
  ⟨471, 404, 5, 10, 120⟩,
  ⟨471, 448, 4, 10, 104⟩,
  ⟨471, 449, 4, 12, 112⟩,
  ⟨471, 450, 4, 12, 112⟩,
  ⟨471, 452, 4, 10, 114⟩,
  ⟨471, 453, 4, 12, 116⟩,
  ⟨471, 464, 4, 10, 114⟩,
  ⟨471, 466, 4, 12, 116⟩,
  ⟨471, 468, 4, 12, 122⟩]

theorem erdos1011PriceS10A7L5EdgeRange471Keys : erdos1011PriceS10A7L5EdgeRange471Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange471Domain 471 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange471Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange471Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange471 {R J : Nat}
    (hR : 471 ≤ R ∧ R < 472) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange471Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange471Keys erdos1011PriceS10A7L5EdgeRange471Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange471
