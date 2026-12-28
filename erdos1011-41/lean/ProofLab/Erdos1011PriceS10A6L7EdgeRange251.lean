import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange251Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange251Table : List Erdos1011PriceWitness := [
  ⟨251, 1, 6, 6, 52⟩,
  ⟨251, 2, 6, 4, 52⟩,
  ⟨251, 8, 6, 4, 52⟩,
  ⟨251, 9, 6, 6, 84⟩,
  ⟨251, 10, 6, 6, 84⟩,
  ⟨251, 16, 6, 6, 52⟩,
  ⟨251, 17, 6, 8, 84⟩,
  ⟨251, 18, 6, 6, 84⟩,
  ⟨251, 32, 6, 6, 52⟩,
  ⟨251, 33, 6, 8, 84⟩,
  ⟨251, 34, 6, 6, 84⟩,
  ⟨251, 40, 6, 6, 84⟩,
  ⟨251, 41, 6, 8, 106⟩,
  ⟨251, 42, 6, 8, 106⟩,
  ⟨251, 64, 6, 6, 52⟩,
  ⟨251, 66, 6, 6, 84⟩,
  ⟨251, 72, 6, 6, 84⟩,
  ⟨251, 74, 6, 8, 106⟩,
  ⟨251, 80, 6, 8, 84⟩,
  ⟨251, 82, 6, 8, 106⟩,
  ⟨251, 128, 6, 6, 52⟩,
  ⟨251, 129, 6, 8, 84⟩,
  ⟨251, 130, 6, 6, 84⟩,
  ⟨251, 136, 6, 6, 84⟩,
  ⟨251, 137, 6, 8, 106⟩,
  ⟨251, 138, 6, 8, 106⟩,
  ⟨251, 144, 6, 8, 84⟩,
  ⟨251, 145, 4, 10, 104⟩,
  ⟨251, 146, 6, 8, 106⟩,
  ⟨251, 160, 6, 8, 84⟩,
  ⟨251, 161, 4, 10, 106⟩,
  ⟨251, 162, 6, 8, 106⟩,
  ⟨251, 168, 6, 8, 106⟩,
  ⟨251, 169, 4, 10, 116⟩,
  ⟨251, 170, 5, 10, 120⟩,
  ⟨251, 192, 6, 8, 84⟩,
  ⟨251, 194, 6, 8, 106⟩,
  ⟨251, 200, 6, 8, 106⟩,
  ⟨251, 202, 5, 10, 120⟩,
  ⟨251, 208, 4, 10, 106⟩,
  ⟨251, 210, 4, 10, 116⟩,
  ⟨252, 4, 8, 6, 48⟩,
  ⟨252, 8, 8, 8, 48⟩,
  ⟨252, 16, 8, 8, 48⟩,
  ⟨252, 20, 6, 8, 80⟩,
  ⟨252, 32, 8, 8, 48⟩,
  ⟨252, 36, 6, 8, 80⟩,
  ⟨252, 40, 6, 8, 80⟩,
  ⟨252, 64, 8, 6, 48⟩,
  ⟨252, 68, 6, 8, 80⟩,
  ⟨252, 72, 6, 8, 80⟩,
  ⟨252, 80, 6, 8, 80⟩,
  ⟨252, 84, 6, 8, 96⟩,
  ⟨252, 128, 8, 8, 48⟩,
  ⟨252, 132, 6, 8, 80⟩,
  ⟨252, 136, 6, 8, 80⟩,
  ⟨252, 144, 6, 8, 80⟩,
  ⟨252, 148, 6, 10, 96⟩,
  ⟨252, 160, 6, 8, 80⟩,
  ⟨252, 164, 6, 10, 96⟩,
  ⟨252, 168, 6, 10, 96⟩,
  ⟨252, 192, 6, 8, 80⟩,
  ⟨252, 196, 6, 8, 96⟩,
  ⟨252, 200, 6, 10, 96⟩,
  ⟨252, 208, 6, 10, 96⟩,
  ⟨252, 212, 6, 10, 102⟩]

theorem erdos1011PriceS10A6L7EdgeRange251Keys : erdos1011PriceS10A6L7EdgeRange251Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange251Domain 251 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange251Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange251Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange251 {R J : Nat}
    (hR : 251 ≤ R ∧ R < 253) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange251Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange251Keys erdos1011PriceS10A6L7EdgeRange251Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange251
