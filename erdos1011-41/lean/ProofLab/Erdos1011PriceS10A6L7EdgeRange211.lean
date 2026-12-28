import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange211Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange211Table : List Erdos1011PriceWitness := [
  ⟨211, 1, 8, 10, 48⟩,
  ⟨211, 2, 8, 8, 50⟩,
  ⟨211, 16, 10, 6, 48⟩,
  ⟨211, 17, 8, 10, 74⟩,
  ⟨211, 18, 8, 8, 74⟩,
  ⟨211, 64, 10, 8, 48⟩,
  ⟨211, 66, 8, 8, 76⟩,
  ⟨211, 80, 8, 8, 76⟩,
  ⟨211, 82, 8, 10, 86⟩,
  ⟨211, 128, 8, 10, 48⟩,
  ⟨211, 129, 8, 10, 74⟩,
  ⟨211, 130, 8, 10, 74⟩,
  ⟨211, 144, 8, 10, 74⟩,
  ⟨211, 145, 8, 10, 86⟩,
  ⟨211, 146, 8, 10, 84⟩,
  ⟨211, 192, 8, 10, 74⟩,
  ⟨211, 194, 8, 10, 86⟩,
  ⟨211, 208, 8, 10, 86⟩,
  ⟨211, 210, 8, 10, 84⟩,
  ⟨212, 4, 10, 8, 44⟩,
  ⟨212, 16, 10, 8, 42⟩,
  ⟨212, 20, 10, 8, 64⟩,
  ⟨212, 64, 10, 8, 44⟩,
  ⟨212, 68, 10, 8, 64⟩,
  ⟨212, 80, 10, 8, 64⟩,
  ⟨212, 84, 10, 10, 64⟩,
  ⟨212, 128, 8, 12, 40⟩,
  ⟨212, 132, 8, 12, 58⟩,
  ⟨212, 144, 8, 10, 60⟩,
  ⟨212, 148, 8, 12, 62⟩,
  ⟨212, 192, 8, 12, 58⟩,
  ⟨212, 196, 6, 12, 58⟩,
  ⟨212, 208, 8, 12, 62⟩,
  ⟨212, 212, 0, 12, 48⟩,
  ⟨213, 1, 10, 8, 52⟩,
  ⟨213, 4, 10, 6, 50⟩,
  ⟨213, 5, 10, 8, 82⟩,
  ⟨213, 16, 10, 6, 50⟩,
  ⟨213, 17, 10, 8, 80⟩,
  ⟨213, 20, 10, 8, 78⟩,
  ⟨213, 21, 10, 8, 92⟩,
  ⟨213, 64, 10, 8, 52⟩,
  ⟨213, 68, 10, 8, 80⟩,
  ⟨213, 80, 10, 8, 82⟩,
  ⟨213, 84, 10, 8, 92⟩,
  ⟨213, 128, 8, 10, 48⟩,
  ⟨213, 129, 8, 10, 74⟩,
  ⟨213, 132, 8, 10, 74⟩,
  ⟨213, 133, 6, 10, 86⟩,
  ⟨213, 144, 8, 10, 74⟩,
  ⟨213, 145, 6, 10, 84⟩,
  ⟨213, 148, 8, 10, 84⟩,
  ⟨213, 149, 8, 10, 82⟩,
  ⟨213, 192, 8, 10, 74⟩,
  ⟨213, 196, 6, 10, 84⟩,
  ⟨213, 208, 6, 10, 86⟩,
  ⟨213, 212, 8, 10, 82⟩,
  ⟨214, 2, 10, 8, 52⟩,
  ⟨214, 4, 10, 8, 52⟩,
  ⟨214, 16, 10, 6, 50⟩,
  ⟨214, 18, 10, 8, 80⟩,
  ⟨214, 20, 10, 8, 82⟩,
  ⟨214, 64, 10, 6, 50⟩,
  ⟨214, 66, 10, 8, 82⟩,
  ⟨214, 68, 10, 8, 80⟩,
  ⟨214, 80, 10, 8, 78⟩,
  ⟨214, 82, 10, 8, 92⟩,
  ⟨214, 84, 10, 8, 92⟩,
  ⟨214, 128, 8, 10, 48⟩,
  ⟨214, 130, 8, 10, 74⟩,
  ⟨214, 132, 8, 10, 74⟩,
  ⟨214, 144, 8, 10, 74⟩,
  ⟨214, 146, 6, 10, 84⟩,
  ⟨214, 148, 6, 10, 86⟩,
  ⟨214, 192, 8, 10, 74⟩,
  ⟨214, 194, 6, 10, 86⟩,
  ⟨214, 196, 6, 10, 84⟩,
  ⟨214, 208, 8, 10, 84⟩,
  ⟨214, 210, 8, 10, 82⟩,
  ⟨214, 212, 8, 10, 82⟩]

theorem erdos1011PriceS10A6L7EdgeRange211Keys : erdos1011PriceS10A6L7EdgeRange211Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange211Domain 211 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange211Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange211Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange211 {R J : Nat}
    (hR : 211 ≤ R ∧ R < 215) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange211Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange211Keys erdos1011PriceS10A6L7EdgeRange211Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange211
