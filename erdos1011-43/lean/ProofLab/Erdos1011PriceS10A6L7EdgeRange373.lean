import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange373Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange373Table : List Erdos1011PriceWitness := [
  ⟨373, 1, 8, 6, 54⟩,
  ⟨373, 4, 8, 4, 52⟩,
  ⟨373, 5, 8, 6, 86⟩,
  ⟨373, 16, 8, 6, 54⟩,
  ⟨373, 17, 8, 8, 86⟩,
  ⟨373, 20, 8, 6, 86⟩,
  ⟨373, 21, 8, 8, 104⟩,
  ⟨373, 32, 8, 8, 54⟩,
  ⟨373, 33, 8, 8, 88⟩,
  ⟨373, 36, 8, 8, 86⟩,
  ⟨373, 37, 8, 8, 106⟩,
  ⟨373, 64, 8, 8, 54⟩,
  ⟨373, 68, 8, 8, 86⟩,
  ⟨373, 80, 8, 8, 88⟩,
  ⟨373, 84, 8, 8, 106⟩,
  ⟨373, 256, 8, 8, 54⟩,
  ⟨373, 257, 8, 8, 88⟩,
  ⟨373, 260, 8, 8, 86⟩,
  ⟨373, 261, 8, 8, 106⟩,
  ⟨373, 272, 8, 8, 88⟩,
  ⟨373, 273, 8, 10, 106⟩,
  ⟨373, 276, 8, 8, 106⟩,
  ⟨373, 277, 8, 10, 110⟩,
  ⟨373, 288, 6, 10, 86⟩,
  ⟨373, 289, 6, 10, 102⟩,
  ⟨373, 292, 6, 10, 102⟩,
  ⟨373, 293, 6, 10, 108⟩,
  ⟨373, 320, 6, 10, 86⟩,
  ⟨373, 324, 6, 10, 102⟩,
  ⟨373, 336, 6, 10, 102⟩,
  ⟨373, 340, 6, 10, 108⟩,
  ⟨374, 2, 8, 6, 52⟩,
  ⟨374, 4, 8, 6, 52⟩,
  ⟨374, 16, 8, 6, 52⟩,
  ⟨374, 18, 8, 8, 84⟩,
  ⟨374, 20, 8, 8, 86⟩,
  ⟨374, 32, 8, 8, 52⟩,
  ⟨374, 34, 6, 8, 86⟩,
  ⟨374, 36, 6, 8, 86⟩,
  ⟨374, 64, 8, 6, 52⟩,
  ⟨374, 66, 8, 8, 86⟩,
  ⟨374, 68, 8, 8, 84⟩,
  ⟨374, 80, 8, 8, 84⟩,
  ⟨374, 82, 8, 8, 104⟩,
  ⟨374, 84, 8, 8, 104⟩,
  ⟨374, 256, 8, 8, 52⟩,
  ⟨374, 258, 6, 8, 86⟩,
  ⟨374, 260, 6, 8, 86⟩,
  ⟨374, 272, 6, 8, 86⟩,
  ⟨374, 274, 6, 10, 100⟩,
  ⟨374, 276, 6, 10, 102⟩,
  ⟨374, 288, 6, 10, 78⟩,
  ⟨374, 290, 6, 10, 94⟩,
  ⟨374, 292, 6, 10, 94⟩,
  ⟨374, 320, 6, 8, 86⟩,
  ⟨374, 322, 6, 10, 102⟩,
  ⟨374, 324, 6, 10, 100⟩,
  ⟨374, 336, 6, 10, 100⟩,
  ⟨374, 338, 6, 10, 106⟩,
  ⟨374, 340, 6, 10, 106⟩]

theorem erdos1011PriceS10A6L7EdgeRange373Keys : erdos1011PriceS10A6L7EdgeRange373Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange373Domain 373 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange373Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange373Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange373 {R J : Nat}
    (hR : 373 ≤ R ∧ R < 375) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange373Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange373Keys erdos1011PriceS10A6L7EdgeRange373Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange373
