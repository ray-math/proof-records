import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange505Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange505Table : List Erdos1011PriceWitness := [
  ⟨505, 1, 6, 4, 42⟩,
  ⟨505, 8, 6, 4, 42⟩,
  ⟨505, 9, 4, 6, 72⟩,
  ⟨505, 16, 6, 6, 42⟩,
  ⟨505, 32, 6, 6, 42⟩,
  ⟨505, 33, 4, 6, 72⟩,
  ⟨505, 40, 4, 6, 72⟩,
  ⟨505, 41, 4, 6, 88⟩,
  ⟨505, 48, 4, 6, 72⟩,
  ⟨505, 64, 6, 6, 42⟩,
  ⟨505, 65, 4, 6, 72⟩,
  ⟨505, 72, 4, 6, 72⟩,
  ⟨505, 73, 4, 6, 88⟩,
  ⟨505, 80, 4, 6, 72⟩,
  ⟨505, 96, 4, 6, 72⟩,
  ⟨505, 97, 4, 8, 88⟩,
  ⟨505, 104, 4, 8, 88⟩,
  ⟨505, 105, 4, 8, 98⟩,
  ⟨505, 112, 4, 8, 88⟩,
  ⟨505, 128, 6, 6, 42⟩,
  ⟨505, 129, 4, 6, 72⟩,
  ⟨505, 136, 4, 6, 72⟩,
  ⟨505, 137, 4, 6, 88⟩,
  ⟨505, 144, 4, 6, 72⟩,
  ⟨505, 160, 4, 6, 72⟩,
  ⟨505, 161, 4, 8, 88⟩,
  ⟨505, 168, 4, 8, 88⟩,
  ⟨505, 169, 4, 8, 98⟩,
  ⟨505, 176, 4, 8, 88⟩,
  ⟨505, 192, 4, 6, 72⟩,
  ⟨505, 193, 4, 8, 88⟩,
  ⟨505, 200, 4, 8, 88⟩,
  ⟨505, 201, 4, 8, 98⟩,
  ⟨505, 208, 4, 8, 88⟩,
  ⟨505, 224, 4, 8, 88⟩,
  ⟨505, 225, 4, 10, 100⟩,
  ⟨505, 232, 4, 10, 100⟩,
  ⟨505, 233, 4, 10, 104⟩,
  ⟨505, 240, 4, 10, 100⟩,
  ⟨505, 256, 6, 6, 42⟩,
  ⟨505, 257, 4, 6, 72⟩,
  ⟨505, 264, 4, 6, 72⟩,
  ⟨505, 265, 4, 6, 88⟩,
  ⟨505, 272, 4, 6, 72⟩,
  ⟨505, 288, 4, 6, 72⟩,
  ⟨505, 289, 4, 8, 88⟩,
  ⟨505, 296, 4, 8, 88⟩,
  ⟨505, 297, 4, 8, 98⟩,
  ⟨505, 304, 4, 8, 88⟩,
  ⟨505, 320, 4, 6, 72⟩,
  ⟨505, 321, 4, 8, 88⟩,
  ⟨505, 328, 4, 8, 88⟩,
  ⟨505, 329, 4, 8, 98⟩,
  ⟨505, 336, 4, 8, 88⟩,
  ⟨505, 352, 4, 8, 88⟩,
  ⟨505, 353, 4, 10, 100⟩,
  ⟨505, 360, 4, 10, 100⟩,
  ⟨505, 361, 4, 10, 104⟩,
  ⟨505, 368, 4, 10, 100⟩,
  ⟨505, 384, 4, 6, 72⟩,
  ⟨505, 385, 4, 8, 88⟩,
  ⟨505, 392, 4, 8, 88⟩,
  ⟨505, 393, 4, 8, 98⟩,
  ⟨505, 400, 4, 8, 88⟩,
  ⟨505, 416, 4, 8, 88⟩,
  ⟨505, 417, 4, 10, 100⟩,
  ⟨505, 424, 4, 10, 100⟩,
  ⟨505, 425, 4, 10, 104⟩,
  ⟨505, 432, 4, 10, 100⟩,
  ⟨505, 448, 4, 8, 88⟩,
  ⟨505, 449, 4, 10, 100⟩,
  ⟨505, 456, 4, 10, 100⟩,
  ⟨505, 457, 4, 10, 104⟩,
  ⟨505, 464, 4, 10, 100⟩,
  ⟨505, 480, 4, 10, 100⟩,
  ⟨505, 481, 2, 12, 104⟩,
  ⟨505, 488, 2, 12, 104⟩,
  ⟨505, 489, 2, 12, 104⟩,
  ⟨505, 496, 2, 12, 102⟩]

theorem erdos1011PriceS10A7L5EdgeRange505Keys : erdos1011PriceS10A7L5EdgeRange505Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange505Domain 505 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange505Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange505Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange505 {R J : Nat}
    (hR : 505 ≤ R ∧ R < 506) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange505Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange505Keys erdos1011PriceS10A7L5EdgeRange505Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange505
