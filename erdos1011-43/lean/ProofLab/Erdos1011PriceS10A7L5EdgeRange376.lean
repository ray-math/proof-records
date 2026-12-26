import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange376Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange376Table : List Erdos1011PriceWitness := [
  ⟨376, 8, 8, 8, 46⟩,
  ⟨376, 16, 8, 8, 46⟩,
  ⟨376, 32, 8, 8, 46⟩,
  ⟨376, 40, 8, 10, 72⟩,
  ⟨376, 48, 8, 10, 72⟩,
  ⟨376, 64, 8, 8, 46⟩,
  ⟨376, 72, 8, 10, 72⟩,
  ⟨376, 80, 8, 10, 72⟩,
  ⟨376, 96, 8, 10, 72⟩,
  ⟨376, 104, 8, 10, 86⟩,
  ⟨376, 112, 8, 10, 86⟩,
  ⟨376, 256, 8, 8, 46⟩,
  ⟨376, 264, 8, 10, 72⟩,
  ⟨376, 272, 8, 10, 72⟩,
  ⟨376, 288, 8, 10, 72⟩,
  ⟨376, 296, 8, 10, 86⟩,
  ⟨376, 304, 8, 10, 86⟩,
  ⟨376, 320, 8, 10, 72⟩,
  ⟨376, 328, 8, 10, 86⟩,
  ⟨376, 336, 8, 10, 86⟩,
  ⟨376, 352, 6, 12, 82⟩,
  ⟨376, 360, 6, 12, 82⟩,
  ⟨376, 368, 6, 12, 82⟩,
  ⟨377, 1, 8, 6, 48⟩,
  ⟨377, 8, 8, 6, 48⟩,
  ⟨377, 9, 6, 8, 80⟩,
  ⟨377, 16, 8, 8, 48⟩,
  ⟨377, 32, 8, 8, 48⟩,
  ⟨377, 33, 6, 8, 80⟩,
  ⟨377, 40, 6, 8, 80⟩,
  ⟨377, 41, 6, 8, 96⟩,
  ⟨377, 48, 6, 8, 80⟩,
  ⟨377, 64, 8, 8, 48⟩,
  ⟨377, 65, 6, 8, 80⟩,
  ⟨377, 72, 6, 8, 80⟩,
  ⟨377, 73, 6, 8, 96⟩,
  ⟨377, 80, 6, 8, 80⟩,
  ⟨377, 96, 6, 8, 80⟩,
  ⟨377, 97, 6, 10, 96⟩,
  ⟨377, 104, 6, 10, 96⟩,
  ⟨377, 105, 6, 10, 102⟩,
  ⟨377, 112, 6, 10, 96⟩,
  ⟨377, 256, 8, 8, 48⟩,
  ⟨377, 257, 6, 8, 80⟩,
  ⟨377, 264, 6, 8, 80⟩,
  ⟨377, 265, 6, 8, 96⟩,
  ⟨377, 272, 6, 8, 80⟩,
  ⟨377, 288, 6, 8, 80⟩,
  ⟨377, 289, 6, 10, 96⟩,
  ⟨377, 296, 6, 10, 96⟩,
  ⟨377, 297, 6, 10, 102⟩,
  ⟨377, 304, 6, 10, 96⟩,
  ⟨377, 320, 6, 8, 80⟩,
  ⟨377, 321, 6, 10, 96⟩,
  ⟨377, 328, 6, 10, 96⟩,
  ⟨377, 329, 6, 10, 102⟩,
  ⟨377, 336, 6, 10, 96⟩,
  ⟨377, 352, 6, 10, 96⟩,
  ⟨377, 353, 6, 12, 104⟩,
  ⟨377, 360, 6, 12, 104⟩,
  ⟨377, 361, 6, 12, 100⟩,
  ⟨377, 368, 4, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange376Keys : erdos1011PriceS10A7L5EdgeRange376Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange376Domain 376 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange376Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange376Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange376 {R J : Nat}
    (hR : 376 ≤ R ∧ R < 378) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange376Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange376Keys erdos1011PriceS10A7L5EdgeRange376Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange376
