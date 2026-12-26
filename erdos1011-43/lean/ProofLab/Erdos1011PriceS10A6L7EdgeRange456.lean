import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange456Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange456Table : List Erdos1011PriceWitness := [
  ⟨456, 8, 10, 8, 38⟩,
  ⟨456, 64, 10, 8, 38⟩,
  ⟨456, 72, 8, 8, 56⟩,
  ⟨456, 128, 8, 10, 38⟩,
  ⟨456, 136, 8, 10, 56⟩,
  ⟨456, 192, 8, 10, 56⟩,
  ⟨456, 200, 8, 10, 58⟩,
  ⟨456, 256, 8, 10, 38⟩,
  ⟨456, 264, 8, 10, 56⟩,
  ⟨456, 320, 8, 10, 56⟩,
  ⟨456, 328, 8, 10, 58⟩,
  ⟨456, 384, 6, 10, 56⟩,
  ⟨456, 392, 6, 12, 58⟩,
  ⟨456, 448, 6, 12, 58⟩,
  ⟨456, 456, 0, 12, 48⟩,
  ⟨457, 1, 8, 8, 40⟩,
  ⟨457, 8, 8, 6, 40⟩,
  ⟨457, 9, 8, 8, 64⟩,
  ⟨457, 64, 8, 8, 40⟩,
  ⟨457, 72, 8, 8, 64⟩,
  ⟨457, 128, 8, 8, 40⟩,
  ⟨457, 129, 8, 8, 68⟩,
  ⟨457, 136, 8, 8, 66⟩,
  ⟨457, 137, 6, 10, 78⟩,
  ⟨457, 192, 8, 8, 68⟩,
  ⟨457, 200, 6, 10, 78⟩,
  ⟨457, 256, 8, 8, 40⟩,
  ⟨457, 257, 8, 8, 68⟩,
  ⟨457, 264, 8, 8, 66⟩,
  ⟨457, 265, 6, 10, 78⟩,
  ⟨457, 320, 8, 8, 68⟩,
  ⟨457, 328, 6, 10, 78⟩,
  ⟨457, 384, 6, 10, 66⟩,
  ⟨457, 385, 6, 10, 76⟩,
  ⟨457, 392, 6, 10, 76⟩,
  ⟨457, 393, 6, 10, 76⟩,
  ⟨457, 448, 6, 10, 76⟩,
  ⟨457, 456, 6, 10, 76⟩,
  ⟨458, 2, 8, 6, 46⟩,
  ⟨458, 8, 8, 6, 48⟩,
  ⟨458, 10, 8, 6, 72⟩,
  ⟨458, 64, 8, 6, 48⟩,
  ⟨458, 66, 8, 6, 72⟩,
  ⟨458, 72, 8, 6, 72⟩,
  ⟨458, 74, 8, 8, 80⟩,
  ⟨458, 128, 8, 10, 46⟩,
  ⟨458, 130, 8, 8, 72⟩,
  ⟨458, 136, 8, 10, 72⟩,
  ⟨458, 138, 8, 10, 82⟩,
  ⟨458, 192, 8, 10, 72⟩,
  ⟨458, 194, 8, 10, 82⟩,
  ⟨458, 200, 8, 10, 82⟩,
  ⟨458, 202, 8, 10, 76⟩,
  ⟨458, 256, 8, 10, 46⟩,
  ⟨458, 258, 8, 8, 72⟩,
  ⟨458, 264, 8, 10, 72⟩,
  ⟨458, 266, 8, 10, 82⟩,
  ⟨458, 320, 8, 10, 72⟩,
  ⟨458, 322, 8, 10, 82⟩,
  ⟨458, 328, 8, 10, 82⟩,
  ⟨458, 330, 8, 10, 76⟩,
  ⟨458, 384, 6, 10, 64⟩,
  ⟨458, 386, 6, 10, 74⟩,
  ⟨458, 392, 4, 10, 74⟩,
  ⟨458, 394, 4, 10, 74⟩,
  ⟨458, 448, 4, 10, 74⟩,
  ⟨458, 450, 4, 10, 74⟩,
  ⟨458, 456, 4, 10, 68⟩,
  ⟨458, 458, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L7EdgeRange456Keys : erdos1011PriceS10A6L7EdgeRange456Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange456Domain 456 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange456Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange456Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange456 {R J : Nat}
    (hR : 456 ≤ R ∧ R < 459) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange456Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange456Keys erdos1011PriceS10A6L7EdgeRange456Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange456
