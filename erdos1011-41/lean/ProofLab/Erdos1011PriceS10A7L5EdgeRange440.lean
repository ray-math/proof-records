import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange440Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange440Table : List Erdos1011PriceWitness := [
  ⟨440, 8, 8, 8, 46⟩,
  ⟨440, 16, 8, 8, 46⟩,
  ⟨440, 32, 8, 8, 46⟩,
  ⟨440, 40, 8, 10, 72⟩,
  ⟨440, 48, 8, 10, 72⟩,
  ⟨440, 128, 8, 8, 46⟩,
  ⟨440, 136, 8, 10, 72⟩,
  ⟨440, 144, 8, 10, 72⟩,
  ⟨440, 160, 8, 10, 72⟩,
  ⟨440, 168, 8, 10, 86⟩,
  ⟨440, 176, 8, 10, 86⟩,
  ⟨440, 256, 8, 8, 46⟩,
  ⟨440, 264, 8, 10, 72⟩,
  ⟨440, 272, 8, 10, 72⟩,
  ⟨440, 288, 8, 10, 72⟩,
  ⟨440, 296, 8, 10, 86⟩,
  ⟨440, 304, 8, 10, 86⟩,
  ⟨440, 384, 8, 10, 72⟩,
  ⟨440, 392, 8, 10, 86⟩,
  ⟨440, 400, 8, 10, 86⟩,
  ⟨440, 416, 6, 12, 82⟩,
  ⟨440, 424, 6, 12, 82⟩,
  ⟨440, 432, 6, 12, 82⟩,
  ⟨441, 1, 8, 6, 48⟩,
  ⟨441, 8, 8, 6, 48⟩,
  ⟨441, 9, 6, 8, 80⟩,
  ⟨441, 16, 8, 8, 48⟩,
  ⟨441, 32, 8, 8, 48⟩,
  ⟨441, 33, 6, 8, 80⟩,
  ⟨441, 40, 6, 8, 80⟩,
  ⟨441, 41, 6, 8, 96⟩,
  ⟨441, 48, 6, 8, 80⟩,
  ⟨441, 128, 8, 8, 48⟩,
  ⟨441, 129, 6, 8, 80⟩,
  ⟨441, 136, 6, 8, 80⟩,
  ⟨441, 137, 6, 8, 96⟩,
  ⟨441, 144, 6, 8, 80⟩,
  ⟨441, 160, 6, 8, 80⟩,
  ⟨441, 161, 6, 10, 96⟩,
  ⟨441, 168, 6, 10, 96⟩,
  ⟨441, 169, 6, 10, 102⟩,
  ⟨441, 176, 6, 10, 96⟩,
  ⟨441, 256, 8, 8, 48⟩,
  ⟨441, 257, 6, 8, 80⟩,
  ⟨441, 264, 6, 8, 80⟩,
  ⟨441, 265, 6, 8, 96⟩,
  ⟨441, 272, 6, 8, 80⟩,
  ⟨441, 288, 6, 8, 80⟩,
  ⟨441, 289, 6, 10, 96⟩,
  ⟨441, 296, 6, 10, 96⟩,
  ⟨441, 297, 6, 10, 102⟩,
  ⟨441, 304, 6, 10, 96⟩,
  ⟨441, 384, 6, 8, 80⟩,
  ⟨441, 385, 6, 10, 96⟩,
  ⟨441, 392, 6, 10, 96⟩,
  ⟨441, 393, 6, 10, 102⟩,
  ⟨441, 400, 6, 10, 96⟩,
  ⟨441, 416, 6, 10, 96⟩,
  ⟨441, 417, 6, 12, 104⟩,
  ⟨441, 424, 6, 12, 104⟩,
  ⟨441, 425, 6, 12, 100⟩,
  ⟨441, 432, 4, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange440Keys : erdos1011PriceS10A7L5EdgeRange440Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange440Domain 440 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange440Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange440Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange440 {R J : Nat}
    (hR : 440 ≤ R ∧ R < 442) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange440Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange440Keys erdos1011PriceS10A7L5EdgeRange440Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange440
