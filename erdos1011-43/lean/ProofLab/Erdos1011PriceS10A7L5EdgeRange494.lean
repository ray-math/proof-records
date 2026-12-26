import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange494Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange494Table : List Erdos1011PriceWitness := [
  ⟨494, 2, 6, 4, 42⟩,
  ⟨494, 4, 6, 6, 42⟩,
  ⟨494, 8, 6, 4, 42⟩,
  ⟨494, 10, 4, 6, 72⟩,
  ⟨494, 32, 6, 6, 42⟩,
  ⟨494, 34, 4, 6, 72⟩,
  ⟨494, 36, 4, 6, 72⟩,
  ⟨494, 40, 4, 6, 72⟩,
  ⟨494, 42, 4, 6, 88⟩,
  ⟨494, 64, 6, 6, 42⟩,
  ⟨494, 66, 4, 6, 72⟩,
  ⟨494, 68, 4, 6, 72⟩,
  ⟨494, 72, 4, 6, 72⟩,
  ⟨494, 74, 4, 6, 88⟩,
  ⟨494, 96, 4, 6, 72⟩,
  ⟨494, 98, 4, 8, 88⟩,
  ⟨494, 100, 4, 8, 88⟩,
  ⟨494, 104, 4, 8, 88⟩,
  ⟨494, 106, 4, 8, 98⟩,
  ⟨494, 128, 6, 6, 42⟩,
  ⟨494, 130, 4, 6, 72⟩,
  ⟨494, 132, 4, 6, 72⟩,
  ⟨494, 136, 4, 6, 72⟩,
  ⟨494, 138, 4, 6, 88⟩,
  ⟨494, 160, 4, 6, 72⟩,
  ⟨494, 162, 4, 8, 88⟩,
  ⟨494, 164, 4, 8, 88⟩,
  ⟨494, 168, 4, 8, 88⟩,
  ⟨494, 170, 4, 8, 98⟩,
  ⟨494, 192, 4, 6, 72⟩,
  ⟨494, 194, 4, 8, 88⟩,
  ⟨494, 196, 4, 8, 88⟩,
  ⟨494, 200, 4, 8, 88⟩,
  ⟨494, 202, 4, 8, 98⟩,
  ⟨494, 224, 4, 8, 88⟩,
  ⟨494, 226, 4, 10, 100⟩,
  ⟨494, 228, 4, 10, 100⟩,
  ⟨494, 232, 4, 10, 100⟩,
  ⟨494, 234, 4, 10, 104⟩,
  ⟨494, 256, 6, 6, 42⟩,
  ⟨494, 258, 4, 6, 72⟩,
  ⟨494, 260, 4, 6, 72⟩,
  ⟨494, 264, 4, 6, 72⟩,
  ⟨494, 266, 4, 6, 88⟩,
  ⟨494, 288, 4, 6, 72⟩,
  ⟨494, 290, 4, 8, 88⟩,
  ⟨494, 292, 4, 8, 88⟩,
  ⟨494, 296, 4, 8, 88⟩,
  ⟨494, 298, 4, 8, 98⟩,
  ⟨494, 320, 4, 6, 72⟩,
  ⟨494, 322, 4, 8, 88⟩,
  ⟨494, 324, 4, 8, 88⟩,
  ⟨494, 328, 4, 8, 88⟩,
  ⟨494, 330, 4, 8, 98⟩,
  ⟨494, 352, 4, 8, 88⟩,
  ⟨494, 354, 4, 10, 100⟩,
  ⟨494, 356, 4, 10, 100⟩,
  ⟨494, 360, 4, 10, 100⟩,
  ⟨494, 362, 4, 10, 104⟩,
  ⟨494, 384, 4, 6, 72⟩,
  ⟨494, 386, 4, 8, 88⟩,
  ⟨494, 388, 4, 8, 88⟩,
  ⟨494, 392, 4, 8, 88⟩,
  ⟨494, 394, 4, 8, 98⟩,
  ⟨494, 416, 4, 8, 88⟩,
  ⟨494, 418, 4, 10, 100⟩,
  ⟨494, 420, 4, 10, 100⟩,
  ⟨494, 424, 4, 10, 100⟩,
  ⟨494, 426, 4, 10, 104⟩,
  ⟨494, 448, 4, 8, 88⟩,
  ⟨494, 450, 4, 10, 100⟩,
  ⟨494, 452, 4, 10, 100⟩,
  ⟨494, 456, 4, 10, 100⟩,
  ⟨494, 458, 4, 10, 104⟩,
  ⟨494, 480, 4, 10, 100⟩,
  ⟨494, 482, 2, 12, 104⟩,
  ⟨494, 484, 2, 12, 102⟩,
  ⟨494, 488, 2, 12, 104⟩,
  ⟨494, 490, 2, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange494Keys : erdos1011PriceS10A7L5EdgeRange494Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange494Domain 494 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange494Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange494Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange494 {R J : Nat}
    (hR : 494 ≤ R ∧ R < 495) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange494Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange494Keys erdos1011PriceS10A7L5EdgeRange494Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange494
