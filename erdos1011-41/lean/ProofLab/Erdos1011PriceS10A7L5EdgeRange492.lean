import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange492Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange492Table : List Erdos1011PriceWitness := [
  ⟨492, 4, 6, 6, 44⟩,
  ⟨492, 8, 6, 6, 44⟩,
  ⟨492, 32, 6, 6, 44⟩,
  ⟨492, 36, 6, 8, 70⟩,
  ⟨492, 40, 6, 8, 70⟩,
  ⟨492, 64, 6, 6, 44⟩,
  ⟨492, 68, 6, 8, 70⟩,
  ⟨492, 72, 6, 8, 70⟩,
  ⟨492, 96, 6, 8, 70⟩,
  ⟨492, 100, 6, 8, 88⟩,
  ⟨492, 104, 6, 8, 88⟩,
  ⟨492, 128, 6, 6, 44⟩,
  ⟨492, 132, 6, 8, 70⟩,
  ⟨492, 136, 6, 8, 70⟩,
  ⟨492, 160, 6, 8, 70⟩,
  ⟨492, 164, 6, 8, 88⟩,
  ⟨492, 168, 6, 8, 88⟩,
  ⟨492, 192, 6, 8, 70⟩,
  ⟨492, 196, 6, 8, 88⟩,
  ⟨492, 200, 6, 8, 88⟩,
  ⟨492, 224, 4, 10, 88⟩,
  ⟨492, 228, 4, 10, 94⟩,
  ⟨492, 232, 4, 10, 94⟩,
  ⟨492, 256, 6, 6, 44⟩,
  ⟨492, 260, 6, 8, 70⟩,
  ⟨492, 264, 6, 8, 70⟩,
  ⟨492, 288, 6, 8, 70⟩,
  ⟨492, 292, 6, 8, 88⟩,
  ⟨492, 296, 6, 8, 88⟩,
  ⟨492, 320, 6, 8, 70⟩,
  ⟨492, 324, 6, 8, 88⟩,
  ⟨492, 328, 6, 8, 88⟩,
  ⟨492, 352, 4, 10, 88⟩,
  ⟨492, 356, 4, 10, 94⟩,
  ⟨492, 360, 4, 10, 94⟩,
  ⟨492, 384, 6, 8, 70⟩,
  ⟨492, 388, 6, 8, 88⟩,
  ⟨492, 392, 6, 8, 88⟩,
  ⟨492, 416, 4, 10, 88⟩,
  ⟨492, 420, 4, 10, 94⟩,
  ⟨492, 424, 4, 10, 94⟩,
  ⟨492, 448, 4, 10, 88⟩,
  ⟨492, 452, 4, 10, 94⟩,
  ⟨492, 456, 4, 10, 94⟩,
  ⟨492, 480, 4, 12, 90⟩,
  ⟨492, 484, 2, 12, 90⟩,
  ⟨492, 488, 2, 12, 90⟩]

theorem erdos1011PriceS10A7L5EdgeRange492Keys : erdos1011PriceS10A7L5EdgeRange492Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange492Domain 492 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange492Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange492Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange492 {R J : Nat}
    (hR : 492 ≤ R ∧ R < 493) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange492Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange492Keys erdos1011PriceS10A7L5EdgeRange492Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange492
