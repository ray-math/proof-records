import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange821Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange821Table : List Erdos1011PriceWitness := [
  ⟨821, 1, 8, 4, 50⟩,
  ⟨821, 4, 8, 4, 50⟩,
  ⟨821, 5, 8, 6, 80⟩,
  ⟨821, 16, 8, 6, 52⟩,
  ⟨821, 17, 8, 6, 82⟩,
  ⟨821, 20, 8, 6, 84⟩,
  ⟨821, 21, 8, 6, 100⟩,
  ⟨821, 32, 8, 6, 52⟩,
  ⟨821, 33, 8, 6, 84⟩,
  ⟨821, 36, 8, 6, 82⟩,
  ⟨821, 37, 8, 6, 100⟩,
  ⟨821, 256, 8, 8, 52⟩,
  ⟨821, 257, 6, 8, 82⟩,
  ⟨821, 260, 6, 8, 82⟩,
  ⟨821, 261, 6, 8, 96⟩,
  ⟨821, 272, 6, 8, 82⟩,
  ⟨821, 273, 6, 8, 96⟩,
  ⟨821, 276, 6, 8, 98⟩,
  ⟨821, 277, 6, 8, 102⟩,
  ⟨821, 288, 6, 8, 82⟩,
  ⟨821, 289, 6, 8, 98⟩,
  ⟨821, 292, 6, 8, 96⟩,
  ⟨821, 293, 6, 8, 102⟩,
  ⟨821, 512, 8, 8, 52⟩,
  ⟨821, 513, 6, 8, 82⟩,
  ⟨821, 516, 6, 8, 82⟩,
  ⟨821, 517, 6, 8, 96⟩,
  ⟨821, 528, 6, 8, 82⟩,
  ⟨821, 529, 6, 8, 96⟩,
  ⟨821, 532, 6, 8, 98⟩,
  ⟨821, 533, 6, 8, 102⟩,
  ⟨821, 544, 6, 8, 82⟩,
  ⟨821, 545, 6, 8, 98⟩,
  ⟨821, 548, 6, 8, 96⟩,
  ⟨821, 549, 6, 8, 102⟩,
  ⟨821, 768, 6, 10, 74⟩,
  ⟨821, 769, 4, 10, 90⟩,
  ⟨821, 772, 4, 10, 90⟩,
  ⟨821, 773, 4, 10, 94⟩,
  ⟨821, 784, 4, 10, 84⟩,
  ⟨821, 785, 4, 10, 88⟩,
  ⟨821, 788, 4, 10, 90⟩,
  ⟨821, 789, 4, 10, 88⟩,
  ⟨821, 800, 4, 10, 84⟩,
  ⟨821, 801, 4, 10, 90⟩,
  ⟨821, 804, 4, 10, 88⟩,
  ⟨821, 805, 4, 10, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange821Keys : erdos1011PriceS10A6L7EdgeRange821Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange821Domain 821 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange821Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange821Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange821 {R J : Nat}
    (hR : 821 ≤ R ∧ R < 822) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange821Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange821Keys erdos1011PriceS10A6L7EdgeRange821Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange821
