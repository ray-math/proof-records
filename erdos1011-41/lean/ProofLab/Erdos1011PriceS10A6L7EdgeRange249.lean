import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange249Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange249Table : List Erdos1011PriceWitness := [
  ⟨249, 1, 8, 6, 48⟩,
  ⟨249, 8, 8, 6, 48⟩,
  ⟨249, 9, 6, 8, 80⟩,
  ⟨249, 16, 8, 8, 48⟩,
  ⟨249, 17, 6, 8, 80⟩,
  ⟨249, 32, 8, 8, 48⟩,
  ⟨249, 33, 6, 8, 80⟩,
  ⟨249, 40, 6, 8, 80⟩,
  ⟨249, 41, 6, 8, 96⟩,
  ⟨249, 64, 8, 8, 48⟩,
  ⟨249, 72, 6, 8, 80⟩,
  ⟨249, 80, 6, 8, 80⟩,
  ⟨249, 128, 8, 8, 48⟩,
  ⟨249, 129, 6, 8, 80⟩,
  ⟨249, 136, 6, 8, 80⟩,
  ⟨249, 137, 6, 8, 96⟩,
  ⟨249, 144, 6, 8, 80⟩,
  ⟨249, 145, 6, 10, 96⟩,
  ⟨249, 160, 6, 8, 80⟩,
  ⟨249, 161, 6, 10, 96⟩,
  ⟨249, 168, 6, 10, 96⟩,
  ⟨249, 169, 6, 10, 102⟩,
  ⟨249, 192, 6, 8, 80⟩,
  ⟨249, 200, 6, 10, 96⟩,
  ⟨249, 208, 6, 10, 96⟩,
  ⟨250, 2, 8, 4, 52⟩,
  ⟨250, 8, 8, 6, 54⟩,
  ⟨250, 10, 8, 6, 86⟩,
  ⟨250, 16, 8, 8, 54⟩,
  ⟨250, 18, 8, 8, 86⟩,
  ⟨250, 32, 8, 8, 54⟩,
  ⟨250, 34, 8, 8, 86⟩,
  ⟨250, 40, 8, 8, 88⟩,
  ⟨250, 42, 8, 8, 106⟩,
  ⟨250, 64, 8, 6, 54⟩,
  ⟨250, 66, 8, 6, 86⟩,
  ⟨250, 72, 8, 8, 86⟩,
  ⟨250, 74, 8, 8, 104⟩,
  ⟨250, 80, 8, 8, 88⟩,
  ⟨250, 82, 8, 8, 106⟩,
  ⟨250, 128, 8, 8, 54⟩,
  ⟨250, 130, 8, 8, 86⟩,
  ⟨250, 136, 8, 8, 88⟩,
  ⟨250, 138, 8, 8, 106⟩,
  ⟨250, 144, 6, 10, 86⟩,
  ⟨250, 146, 6, 10, 102⟩,
  ⟨250, 160, 6, 10, 86⟩,
  ⟨250, 162, 6, 10, 102⟩,
  ⟨250, 168, 6, 10, 102⟩,
  ⟨250, 170, 6, 10, 108⟩,
  ⟨250, 192, 8, 8, 88⟩,
  ⟨250, 194, 8, 8, 106⟩,
  ⟨250, 200, 8, 10, 106⟩,
  ⟨250, 202, 8, 10, 110⟩,
  ⟨250, 208, 6, 10, 102⟩,
  ⟨250, 210, 6, 10, 108⟩]

theorem erdos1011PriceS10A6L7EdgeRange249Keys : erdos1011PriceS10A6L7EdgeRange249Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange249Domain 249 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange249Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange249Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange249 {R J : Nat}
    (hR : 249 ≤ R ∧ R < 251) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange249Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange249Keys erdos1011PriceS10A6L7EdgeRange249Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange249
