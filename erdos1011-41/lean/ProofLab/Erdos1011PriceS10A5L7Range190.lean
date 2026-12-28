import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range190Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range190Table : List Erdos1011PriceWitness := [
  ⟨190, 2, 8, 6, 48⟩,
  ⟨190, 4, 8, 8, 48⟩,
  ⟨190, 8, 8, 8, 48⟩,
  ⟨190, 10, 6, 8, 80⟩,
  ⟨190, 16, 8, 8, 48⟩,
  ⟨190, 18, 6, 8, 80⟩,
  ⟨190, 20, 6, 8, 80⟩,
  ⟨190, 32, 8, 6, 48⟩,
  ⟨190, 34, 6, 8, 80⟩,
  ⟨190, 36, 6, 8, 80⟩,
  ⟨190, 40, 6, 8, 80⟩,
  ⟨190, 42, 6, 8, 96⟩,
  ⟨190, 128, 8, 8, 48⟩,
  ⟨190, 130, 6, 8, 80⟩,
  ⟨190, 132, 6, 8, 80⟩,
  ⟨190, 136, 6, 8, 80⟩,
  ⟨190, 138, 6, 10, 94⟩,
  ⟨190, 144, 6, 8, 80⟩,
  ⟨190, 146, 6, 10, 94⟩,
  ⟨190, 148, 6, 10, 92⟩,
  ⟨190, 160, 6, 8, 80⟩,
  ⟨190, 162, 6, 8, 96⟩,
  ⟨190, 164, 6, 10, 94⟩,
  ⟨190, 168, 6, 10, 94⟩,
  ⟨190, 170, 6, 10, 96⟩,
  ⟨191, 1, 6, 4, 52⟩,
  ⟨191, 2, 6, 6, 52⟩,
  ⟨191, 4, 6, 6, 52⟩,
  ⟨191, 5, 6, 6, 84⟩,
  ⟨191, 8, 6, 6, 52⟩,
  ⟨191, 9, 6, 6, 84⟩,
  ⟨191, 10, 6, 8, 84⟩,
  ⟨191, 16, 6, 6, 52⟩,
  ⟨191, 17, 6, 6, 84⟩,
  ⟨191, 18, 6, 8, 84⟩,
  ⟨191, 20, 6, 8, 84⟩,
  ⟨191, 21, 6, 8, 106⟩,
  ⟨191, 32, 6, 4, 52⟩,
  ⟨191, 33, 6, 6, 84⟩,
  ⟨191, 34, 6, 6, 84⟩,
  ⟨191, 36, 6, 6, 84⟩,
  ⟨191, 37, 6, 8, 106⟩,
  ⟨191, 40, 6, 6, 84⟩,
  ⟨191, 41, 6, 8, 106⟩,
  ⟨191, 42, 6, 8, 106⟩,
  ⟨191, 128, 6, 6, 52⟩,
  ⟨191, 129, 6, 6, 84⟩,
  ⟨191, 130, 6, 8, 84⟩,
  ⟨191, 132, 6, 8, 84⟩,
  ⟨191, 133, 6, 8, 106⟩,
  ⟨191, 136, 6, 8, 84⟩,
  ⟨191, 137, 6, 8, 106⟩,
  ⟨191, 138, 4, 10, 104⟩,
  ⟨191, 144, 6, 8, 84⟩,
  ⟨191, 145, 6, 8, 106⟩,
  ⟨191, 146, 4, 10, 102⟩,
  ⟨191, 148, 4, 10, 104⟩,
  ⟨191, 149, 4, 10, 112⟩,
  ⟨191, 160, 6, 6, 84⟩,
  ⟨191, 161, 6, 8, 106⟩,
  ⟨191, 162, 6, 8, 106⟩,
  ⟨191, 164, 6, 8, 106⟩,
  ⟨191, 165, 5, 10, 118⟩,
  ⟨191, 168, 6, 8, 106⟩,
  ⟨191, 169, 5, 10, 118⟩,
  ⟨191, 170, 4, 10, 112⟩,
  ⟨192, 64, 10, 10, 20⟩,
  ⟨192, 128, 10, 10, 20⟩,
  ⟨192, 192, 0, 10, 20⟩,
  ⟨193, 1, 10, 10, 30⟩,
  ⟨193, 64, 10, 10, 30⟩,
  ⟨193, 128, 10, 10, 30⟩,
  ⟨193, 129, 10, 10, 40⟩,
  ⟨193, 192, 10, 10, 40⟩]

theorem erdos1011PriceS10A5L7Range190Keys : erdos1011PriceS10A5L7Range190Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range190Domain 190 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range190Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range190Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range190 {R J : Nat}
    (hR : 190 ≤ R ∧ R < 194) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range190Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range190Keys erdos1011PriceS10A5L7Range190Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range190
