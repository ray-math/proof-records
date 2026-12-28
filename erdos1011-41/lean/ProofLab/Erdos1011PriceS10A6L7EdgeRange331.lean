import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange331Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange331Table : List Erdos1011PriceWitness := [
  ⟨331, 1, 8, 10, 48⟩,
  ⟨331, 2, 10, 8, 48⟩,
  ⟨331, 8, 10, 6, 48⟩,
  ⟨331, 9, 8, 10, 74⟩,
  ⟨331, 10, 8, 8, 76⟩,
  ⟨331, 64, 8, 8, 50⟩,
  ⟨331, 66, 8, 8, 76⟩,
  ⟨331, 72, 8, 8, 74⟩,
  ⟨331, 74, 8, 10, 86⟩,
  ⟨331, 256, 8, 10, 48⟩,
  ⟨331, 257, 8, 10, 74⟩,
  ⟨331, 258, 8, 10, 74⟩,
  ⟨331, 264, 8, 10, 74⟩,
  ⟨331, 265, 8, 10, 86⟩,
  ⟨331, 266, 8, 10, 86⟩,
  ⟨331, 320, 8, 10, 74⟩,
  ⟨331, 322, 8, 10, 86⟩,
  ⟨331, 328, 8, 10, 84⟩,
  ⟨331, 330, 8, 10, 84⟩,
  ⟨332, 4, 10, 10, 40⟩,
  ⟨332, 8, 10, 10, 40⟩,
  ⟨332, 64, 10, 8, 40⟩,
  ⟨332, 68, 10, 10, 60⟩,
  ⟨332, 72, 10, 10, 60⟩,
  ⟨332, 256, 10, 10, 40⟩,
  ⟨332, 260, 8, 10, 62⟩,
  ⟨332, 264, 8, 10, 62⟩,
  ⟨332, 320, 8, 10, 62⟩,
  ⟨332, 324, 8, 12, 64⟩,
  ⟨332, 328, 8, 12, 64⟩,
  ⟨333, 1, 8, 8, 48⟩,
  ⟨333, 4, 8, 8, 48⟩,
  ⟨333, 5, 8, 8, 76⟩,
  ⟨333, 8, 8, 8, 48⟩,
  ⟨333, 9, 8, 8, 74⟩,
  ⟨333, 64, 8, 8, 48⟩,
  ⟨333, 68, 8, 8, 74⟩,
  ⟨333, 72, 8, 10, 72⟩,
  ⟨333, 256, 8, 10, 46⟩,
  ⟨333, 257, 8, 10, 72⟩,
  ⟨333, 260, 8, 10, 72⟩,
  ⟨333, 261, 8, 10, 86⟩,
  ⟨333, 264, 8, 10, 72⟩,
  ⟨333, 265, 8, 10, 84⟩,
  ⟨333, 320, 8, 10, 72⟩,
  ⟨333, 324, 8, 10, 84⟩,
  ⟨333, 328, 6, 10, 80⟩,
  ⟨334, 2, 10, 8, 48⟩,
  ⟨334, 4, 8, 10, 48⟩,
  ⟨334, 8, 8, 8, 50⟩,
  ⟨334, 10, 8, 8, 76⟩,
  ⟨334, 64, 10, 6, 48⟩,
  ⟨334, 66, 8, 8, 76⟩,
  ⟨334, 68, 8, 10, 74⟩,
  ⟨334, 72, 8, 8, 74⟩,
  ⟨334, 74, 8, 10, 86⟩,
  ⟨334, 256, 8, 10, 48⟩,
  ⟨334, 258, 8, 10, 74⟩,
  ⟨334, 260, 8, 10, 74⟩,
  ⟨334, 264, 8, 10, 74⟩,
  ⟨334, 266, 8, 10, 86⟩,
  ⟨334, 320, 8, 10, 74⟩,
  ⟨334, 322, 8, 10, 86⟩,
  ⟨334, 324, 8, 10, 86⟩,
  ⟨334, 328, 8, 10, 84⟩,
  ⟨334, 330, 8, 10, 84⟩]

theorem erdos1011PriceS10A6L7EdgeRange331Keys : erdos1011PriceS10A6L7EdgeRange331Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange331Domain 331 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange331Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange331Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange331 {R J : Nat}
    (hR : 331 ≤ R ∧ R < 335) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange331Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange331Keys erdos1011PriceS10A6L7EdgeRange331Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange331
