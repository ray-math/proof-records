import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange508Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange508Table : List Erdos1011PriceWitness := [
  ⟨508, 4, 6, 4, 42⟩,
  ⟨508, 8, 6, 6, 42⟩,
  ⟨508, 16, 6, 4, 42⟩,
  ⟨508, 20, 4, 6, 72⟩,
  ⟨508, 32, 6, 6, 42⟩,
  ⟨508, 36, 4, 6, 72⟩,
  ⟨508, 40, 4, 6, 72⟩,
  ⟨508, 48, 4, 6, 72⟩,
  ⟨508, 52, 4, 6, 88⟩,
  ⟨508, 64, 6, 6, 42⟩,
  ⟨508, 68, 4, 6, 72⟩,
  ⟨508, 72, 4, 6, 72⟩,
  ⟨508, 80, 4, 6, 72⟩,
  ⟨508, 84, 4, 6, 88⟩,
  ⟨508, 96, 4, 6, 72⟩,
  ⟨508, 100, 4, 8, 88⟩,
  ⟨508, 104, 4, 8, 88⟩,
  ⟨508, 112, 4, 8, 88⟩,
  ⟨508, 116, 4, 8, 98⟩,
  ⟨508, 128, 6, 6, 42⟩,
  ⟨508, 132, 4, 6, 72⟩,
  ⟨508, 136, 4, 6, 72⟩,
  ⟨508, 144, 4, 6, 72⟩,
  ⟨508, 148, 4, 6, 88⟩,
  ⟨508, 160, 4, 6, 72⟩,
  ⟨508, 164, 4, 8, 88⟩,
  ⟨508, 168, 4, 8, 88⟩,
  ⟨508, 176, 4, 8, 88⟩,
  ⟨508, 180, 4, 8, 98⟩,
  ⟨508, 192, 4, 6, 72⟩,
  ⟨508, 196, 4, 8, 88⟩,
  ⟨508, 200, 4, 8, 88⟩,
  ⟨508, 208, 4, 8, 88⟩,
  ⟨508, 212, 4, 8, 98⟩,
  ⟨508, 224, 4, 8, 88⟩,
  ⟨508, 228, 4, 10, 100⟩,
  ⟨508, 232, 4, 10, 100⟩,
  ⟨508, 240, 4, 10, 100⟩,
  ⟨508, 244, 4, 10, 104⟩,
  ⟨508, 256, 6, 6, 42⟩,
  ⟨508, 260, 4, 6, 72⟩,
  ⟨508, 264, 4, 6, 72⟩,
  ⟨508, 272, 4, 6, 72⟩,
  ⟨508, 276, 4, 6, 88⟩,
  ⟨508, 288, 4, 6, 72⟩,
  ⟨508, 292, 4, 8, 88⟩,
  ⟨508, 296, 4, 8, 88⟩,
  ⟨508, 304, 4, 8, 88⟩,
  ⟨508, 308, 4, 8, 98⟩,
  ⟨508, 320, 4, 6, 72⟩,
  ⟨508, 324, 4, 8, 88⟩,
  ⟨508, 328, 4, 8, 88⟩,
  ⟨508, 336, 4, 8, 88⟩,
  ⟨508, 340, 4, 8, 98⟩,
  ⟨508, 352, 4, 8, 88⟩,
  ⟨508, 356, 4, 10, 100⟩,
  ⟨508, 360, 4, 10, 100⟩,
  ⟨508, 368, 4, 10, 100⟩,
  ⟨508, 372, 4, 10, 104⟩,
  ⟨508, 384, 4, 6, 72⟩,
  ⟨508, 388, 4, 8, 88⟩,
  ⟨508, 392, 4, 8, 88⟩,
  ⟨508, 400, 4, 8, 88⟩,
  ⟨508, 404, 4, 8, 98⟩,
  ⟨508, 416, 4, 8, 88⟩,
  ⟨508, 420, 4, 10, 100⟩,
  ⟨508, 424, 4, 10, 100⟩,
  ⟨508, 432, 4, 10, 100⟩,
  ⟨508, 436, 4, 10, 104⟩,
  ⟨508, 448, 4, 8, 88⟩,
  ⟨508, 452, 4, 10, 100⟩,
  ⟨508, 456, 4, 10, 100⟩,
  ⟨508, 464, 4, 10, 100⟩,
  ⟨508, 468, 4, 10, 104⟩,
  ⟨508, 480, 4, 10, 100⟩,
  ⟨508, 484, 2, 12, 104⟩,
  ⟨508, 488, 2, 12, 102⟩,
  ⟨508, 496, 2, 12, 104⟩,
  ⟨508, 500, 2, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange508Keys : erdos1011PriceS10A7L5EdgeRange508Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange508Domain 508 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange508Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange508Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange508 {R J : Nat}
    (hR : 508 ≤ R ∧ R < 509) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange508Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange508Keys erdos1011PriceS10A7L5EdgeRange508Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange508
