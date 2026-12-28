import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange371Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange371Table : List Erdos1011PriceWitness := [
  ⟨371, 1, 8, 8, 48⟩,
  ⟨371, 2, 8, 6, 48⟩,
  ⟨371, 16, 8, 6, 48⟩,
  ⟨371, 18, 6, 8, 80⟩,
  ⟨371, 32, 8, 8, 48⟩,
  ⟨371, 33, 6, 8, 80⟩,
  ⟨371, 34, 6, 8, 80⟩,
  ⟨371, 48, 6, 8, 80⟩,
  ⟨371, 50, 6, 8, 96⟩,
  ⟨371, 64, 8, 8, 48⟩,
  ⟨371, 65, 6, 8, 80⟩,
  ⟨371, 66, 6, 8, 80⟩,
  ⟨371, 80, 6, 8, 80⟩,
  ⟨371, 82, 6, 8, 96⟩,
  ⟨371, 96, 6, 8, 80⟩,
  ⟨371, 97, 6, 10, 96⟩,
  ⟨371, 98, 6, 10, 96⟩,
  ⟨371, 112, 6, 10, 96⟩,
  ⟨371, 114, 6, 10, 102⟩,
  ⟨371, 256, 8, 8, 48⟩,
  ⟨371, 257, 6, 8, 80⟩,
  ⟨371, 258, 6, 8, 80⟩,
  ⟨371, 272, 6, 8, 80⟩,
  ⟨371, 274, 6, 8, 96⟩,
  ⟨371, 288, 6, 8, 80⟩,
  ⟨371, 289, 6, 10, 96⟩,
  ⟨371, 290, 6, 10, 96⟩,
  ⟨371, 304, 6, 10, 96⟩,
  ⟨371, 306, 6, 10, 102⟩,
  ⟨371, 320, 6, 8, 80⟩,
  ⟨371, 321, 6, 10, 96⟩,
  ⟨371, 322, 6, 10, 96⟩,
  ⟨371, 336, 6, 10, 96⟩,
  ⟨371, 338, 6, 10, 102⟩,
  ⟨371, 352, 6, 10, 96⟩,
  ⟨371, 353, 4, 12, 104⟩,
  ⟨371, 354, 6, 12, 104⟩,
  ⟨371, 368, 6, 12, 104⟩,
  ⟨371, 370, 6, 12, 100⟩,
  ⟨372, 4, 10, 6, 48⟩,
  ⟨372, 16, 10, 6, 48⟩,
  ⟨372, 20, 8, 8, 76⟩,
  ⟨372, 32, 8, 10, 50⟩,
  ⟨372, 36, 8, 10, 76⟩,
  ⟨372, 48, 8, 10, 76⟩,
  ⟨372, 52, 8, 10, 86⟩,
  ⟨372, 64, 8, 10, 50⟩,
  ⟨372, 68, 8, 10, 76⟩,
  ⟨372, 80, 8, 10, 76⟩,
  ⟨372, 84, 8, 10, 86⟩,
  ⟨372, 96, 8, 10, 76⟩,
  ⟨372, 100, 8, 10, 88⟩,
  ⟨372, 112, 8, 10, 88⟩,
  ⟨372, 116, 8, 12, 84⟩,
  ⟨372, 256, 8, 10, 50⟩,
  ⟨372, 260, 8, 10, 76⟩,
  ⟨372, 272, 8, 10, 76⟩,
  ⟨372, 276, 8, 10, 86⟩,
  ⟨372, 288, 8, 10, 76⟩,
  ⟨372, 292, 8, 10, 88⟩,
  ⟨372, 304, 8, 10, 88⟩,
  ⟨372, 308, 8, 12, 84⟩,
  ⟨372, 320, 8, 10, 76⟩,
  ⟨372, 324, 8, 10, 88⟩,
  ⟨372, 336, 8, 10, 88⟩,
  ⟨372, 340, 8, 12, 84⟩,
  ⟨372, 352, 6, 12, 80⟩,
  ⟨372, 356, 4, 12, 80⟩,
  ⟨372, 368, 4, 12, 80⟩,
  ⟨372, 372, 0, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange371Keys : erdos1011PriceS10A7L5EdgeRange371Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange371Domain 371 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange371Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange371Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange371 {R J : Nat}
    (hR : 371 ≤ R ∧ R < 373) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange371Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange371Keys erdos1011PriceS10A7L5EdgeRange371Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange371
