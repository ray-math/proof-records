import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range492Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range492Table : List Erdos1011PriceWitness := [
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
  ⟨492, 224, 4, 10, 86⟩,
  ⟨492, 228, 4, 10, 88⟩,
  ⟨492, 232, 4, 10, 88⟩,
  ⟨492, 256, 6, 6, 44⟩,
  ⟨492, 260, 6, 8, 70⟩,
  ⟨492, 264, 6, 8, 70⟩,
  ⟨492, 288, 6, 8, 70⟩,
  ⟨492, 292, 6, 8, 88⟩,
  ⟨492, 296, 6, 8, 88⟩,
  ⟨492, 320, 6, 8, 70⟩,
  ⟨492, 324, 6, 8, 88⟩,
  ⟨492, 328, 6, 8, 88⟩,
  ⟨492, 352, 4, 10, 86⟩,
  ⟨492, 356, 4, 10, 88⟩,
  ⟨492, 360, 4, 10, 88⟩,
  ⟨492, 384, 6, 8, 70⟩,
  ⟨492, 388, 6, 8, 88⟩,
  ⟨492, 392, 6, 8, 88⟩,
  ⟨492, 416, 4, 10, 86⟩,
  ⟨492, 420, 4, 10, 88⟩,
  ⟨492, 424, 4, 10, 88⟩,
  ⟨492, 448, 4, 10, 86⟩,
  ⟨492, 452, 4, 10, 88⟩,
  ⟨492, 456, 4, 10, 88⟩,
  ⟨492, 480, 4, 10, 80⟩,
  ⟨492, 484, 2, 10, 74⟩,
  ⟨492, 488, 2, 10, 74⟩]

theorem erdos1011PriceS10A5L5Range492Keys : erdos1011PriceS10A5L5Range492Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range492Domain 492 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range492Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range492Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range492 {R J : Nat}
    (hR : 492 ≤ R ∧ R < 493) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range492Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range492Keys erdos1011PriceS10A5L5Range492Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range492
