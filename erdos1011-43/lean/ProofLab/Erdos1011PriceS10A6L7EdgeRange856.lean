import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange856Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange856Table : List Erdos1011PriceWitness := [
  ⟨856, 8, 8, 8, 44⟩,
  ⟨856, 16, 8, 6, 44⟩,
  ⟨856, 64, 8, 6, 42⟩,
  ⟨856, 72, 8, 8, 68⟩,
  ⟨856, 80, 8, 8, 68⟩,
  ⟨856, 256, 8, 8, 44⟩,
  ⟨856, 264, 8, 10, 70⟩,
  ⟨856, 272, 8, 8, 70⟩,
  ⟨856, 320, 8, 8, 68⟩,
  ⟨856, 328, 8, 10, 80⟩,
  ⟨856, 336, 8, 10, 80⟩,
  ⟨856, 512, 8, 8, 44⟩,
  ⟨856, 520, 8, 10, 70⟩,
  ⟨856, 528, 8, 8, 70⟩,
  ⟨856, 576, 8, 8, 68⟩,
  ⟨856, 584, 8, 10, 80⟩,
  ⟨856, 592, 8, 10, 80⟩,
  ⟨856, 768, 6, 10, 64⟩,
  ⟨856, 776, 6, 10, 74⟩,
  ⟨856, 784, 6, 10, 74⟩,
  ⟨856, 832, 6, 10, 74⟩,
  ⟨856, 840, 6, 10, 74⟩,
  ⟨856, 848, 6, 10, 76⟩,
  ⟨857, 1, 6, 6, 48⟩,
  ⟨857, 8, 6, 6, 48⟩,
  ⟨857, 9, 6, 8, 72⟩,
  ⟨857, 16, 8, 6, 46⟩,
  ⟨857, 17, 6, 6, 74⟩,
  ⟨857, 64, 8, 6, 46⟩,
  ⟨857, 72, 6, 6, 74⟩,
  ⟨857, 80, 6, 6, 76⟩,
  ⟨857, 256, 6, 8, 46⟩,
  ⟨857, 257, 6, 8, 72⟩,
  ⟨857, 264, 6, 8, 72⟩,
  ⟨857, 265, 6, 8, 88⟩,
  ⟨857, 272, 6, 8, 72⟩,
  ⟨857, 273, 6, 8, 88⟩,
  ⟨857, 320, 6, 8, 72⟩,
  ⟨857, 328, 6, 8, 88⟩,
  ⟨857, 336, 6, 8, 90⟩,
  ⟨857, 512, 6, 8, 46⟩,
  ⟨857, 513, 6, 8, 72⟩,
  ⟨857, 520, 6, 8, 72⟩,
  ⟨857, 521, 6, 8, 88⟩,
  ⟨857, 528, 6, 8, 72⟩,
  ⟨857, 529, 6, 8, 88⟩,
  ⟨857, 576, 6, 8, 72⟩,
  ⟨857, 584, 6, 8, 88⟩,
  ⟨857, 592, 6, 8, 90⟩,
  ⟨857, 768, 6, 8, 72⟩,
  ⟨857, 769, 4, 10, 86⟩,
  ⟨857, 776, 4, 10, 86⟩,
  ⟨857, 777, 4, 10, 86⟩,
  ⟨857, 784, 6, 10, 88⟩,
  ⟨857, 785, 4, 10, 90⟩,
  ⟨857, 832, 6, 10, 88⟩,
  ⟨857, 840, 4, 10, 90⟩,
  ⟨857, 848, 4, 10, 96⟩]

theorem erdos1011PriceS10A6L7EdgeRange856Keys : erdos1011PriceS10A6L7EdgeRange856Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange856Domain 856 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange856Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange856Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange856 {R J : Nat}
    (hR : 856 ≤ R ∧ R < 858) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange856Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange856Keys erdos1011PriceS10A6L7EdgeRange856Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange856
