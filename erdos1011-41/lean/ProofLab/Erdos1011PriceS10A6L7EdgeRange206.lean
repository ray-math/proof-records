import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange206Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange206Table : List Erdos1011PriceWitness := [
  ⟨206, 2, 10, 8, 48⟩,
  ⟨206, 4, 8, 10, 48⟩,
  ⟨206, 8, 8, 8, 50⟩,
  ⟨206, 10, 8, 8, 76⟩,
  ⟨206, 64, 10, 6, 48⟩,
  ⟨206, 66, 8, 8, 76⟩,
  ⟨206, 68, 8, 10, 74⟩,
  ⟨206, 72, 8, 8, 74⟩,
  ⟨206, 74, 8, 10, 86⟩,
  ⟨206, 128, 8, 10, 48⟩,
  ⟨206, 130, 8, 10, 74⟩,
  ⟨206, 132, 8, 10, 74⟩,
  ⟨206, 136, 8, 10, 74⟩,
  ⟨206, 138, 8, 10, 86⟩,
  ⟨206, 192, 8, 10, 74⟩,
  ⟨206, 194, 8, 10, 86⟩,
  ⟨206, 196, 8, 10, 86⟩,
  ⟨206, 200, 8, 10, 84⟩,
  ⟨206, 202, 8, 10, 84⟩,
  ⟨207, 1, 8, 8, 48⟩,
  ⟨207, 2, 8, 8, 48⟩,
  ⟨207, 4, 8, 8, 48⟩,
  ⟨207, 5, 6, 8, 80⟩,
  ⟨207, 8, 8, 6, 48⟩,
  ⟨207, 9, 6, 8, 80⟩,
  ⟨207, 10, 6, 8, 80⟩,
  ⟨207, 64, 8, 6, 48⟩,
  ⟨207, 66, 6, 8, 80⟩,
  ⟨207, 68, 6, 8, 80⟩,
  ⟨207, 72, 6, 8, 80⟩,
  ⟨207, 74, 6, 8, 96⟩,
  ⟨207, 128, 8, 8, 48⟩,
  ⟨207, 129, 6, 8, 80⟩,
  ⟨207, 130, 6, 8, 80⟩,
  ⟨207, 132, 6, 8, 80⟩,
  ⟨207, 133, 6, 10, 96⟩,
  ⟨207, 136, 6, 8, 80⟩,
  ⟨207, 137, 6, 10, 96⟩,
  ⟨207, 138, 6, 10, 96⟩,
  ⟨207, 192, 6, 8, 80⟩,
  ⟨207, 194, 6, 10, 96⟩,
  ⟨207, 196, 6, 10, 96⟩,
  ⟨207, 200, 6, 8, 96⟩,
  ⟨207, 202, 6, 10, 102⟩,
  ⟨208, 16, 10, 8, 36⟩,
  ⟨208, 64, 10, 8, 36⟩,
  ⟨208, 80, 10, 10, 46⟩,
  ⟨208, 128, 8, 12, 32⟩,
  ⟨208, 144, 8, 12, 42⟩,
  ⟨208, 192, 8, 12, 42⟩,
  ⟨208, 208, 0, 12, 36⟩,
  ⟨209, 1, 10, 10, 42⟩,
  ⟨209, 16, 10, 8, 40⟩,
  ⟨209, 17, 10, 10, 62⟩,
  ⟨209, 64, 10, 8, 42⟩,
  ⟨209, 80, 10, 10, 62⟩,
  ⟨209, 128, 8, 10, 42⟩,
  ⟨209, 129, 8, 12, 58⟩,
  ⟨209, 144, 8, 10, 60⟩,
  ⟨209, 145, 8, 12, 62⟩,
  ⟨209, 192, 8, 10, 60⟩,
  ⟨209, 208, 8, 12, 64⟩,
  ⟨210, 2, 10, 8, 44⟩,
  ⟨210, 16, 10, 8, 44⟩,
  ⟨210, 18, 10, 8, 64⟩,
  ⟨210, 64, 10, 8, 42⟩,
  ⟨210, 66, 10, 8, 64⟩,
  ⟨210, 80, 10, 8, 64⟩,
  ⟨210, 82, 10, 10, 64⟩,
  ⟨210, 128, 8, 12, 40⟩,
  ⟨210, 130, 8, 12, 58⟩,
  ⟨210, 144, 8, 12, 58⟩,
  ⟨210, 146, 6, 12, 58⟩,
  ⟨210, 192, 8, 10, 60⟩,
  ⟨210, 194, 8, 12, 62⟩,
  ⟨210, 208, 8, 12, 62⟩,
  ⟨210, 210, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L7EdgeRange206Keys : erdos1011PriceS10A6L7EdgeRange206Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange206Domain 206 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange206Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange206Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange206 {R J : Nat}
    (hR : 206 ≤ R ∧ R < 211) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange206Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange206Keys erdos1011PriceS10A6L7EdgeRange206Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange206
