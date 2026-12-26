import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange885Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange885Table : List Erdos1011PriceWitness := [
  ⟨885, 1, 6, 4, 50⟩,
  ⟨885, 4, 6, 2, 48⟩,
  ⟨885, 5, 6, 4, 80⟩,
  ⟨885, 16, 6, 4, 50⟩,
  ⟨885, 17, 6, 6, 80⟩,
  ⟨885, 20, 6, 4, 80⟩,
  ⟨885, 21, 6, 6, 100⟩,
  ⟨885, 32, 6, 6, 50⟩,
  ⟨885, 33, 6, 6, 82⟩,
  ⟨885, 36, 6, 6, 80⟩,
  ⟨885, 37, 6, 6, 102⟩,
  ⟨885, 64, 6, 6, 50⟩,
  ⟨885, 68, 6, 6, 80⟩,
  ⟨885, 80, 6, 6, 82⟩,
  ⟨885, 84, 6, 6, 102⟩,
  ⟨885, 256, 6, 6, 50⟩,
  ⟨885, 257, 6, 6, 82⟩,
  ⟨885, 260, 6, 6, 80⟩,
  ⟨885, 261, 6, 6, 102⟩,
  ⟨885, 272, 6, 6, 82⟩,
  ⟨885, 273, 5, 8, 102⟩,
  ⟨885, 276, 6, 6, 102⟩,
  ⟨885, 277, 5, 8, 112⟩,
  ⟨885, 288, 5, 8, 82⟩,
  ⟨885, 289, 4, 8, 100⟩,
  ⟨885, 292, 4, 8, 100⟩,
  ⟨885, 293, 4, 8, 110⟩,
  ⟨885, 320, 5, 8, 82⟩,
  ⟨885, 324, 4, 8, 100⟩,
  ⟨885, 336, 4, 8, 100⟩,
  ⟨885, 340, 4, 8, 110⟩,
  ⟨885, 512, 6, 6, 50⟩,
  ⟨885, 513, 6, 6, 82⟩,
  ⟨885, 516, 6, 6, 80⟩,
  ⟨885, 517, 6, 6, 102⟩,
  ⟨885, 528, 6, 6, 82⟩,
  ⟨885, 529, 5, 8, 102⟩,
  ⟨885, 532, 6, 6, 102⟩,
  ⟨885, 533, 5, 8, 112⟩,
  ⟨885, 544, 5, 8, 82⟩,
  ⟨885, 545, 4, 8, 100⟩,
  ⟨885, 548, 4, 8, 100⟩,
  ⟨885, 549, 4, 8, 110⟩,
  ⟨885, 576, 5, 8, 82⟩,
  ⟨885, 580, 4, 8, 100⟩,
  ⟨885, 592, 4, 8, 100⟩,
  ⟨885, 596, 4, 8, 110⟩,
  ⟨885, 768, 4, 8, 82⟩,
  ⟨885, 769, 4, 8, 98⟩,
  ⟨885, 772, 4, 8, 98⟩,
  ⟨885, 773, 4, 8, 108⟩,
  ⟨885, 784, 4, 8, 98⟩,
  ⟨885, 785, 4, 8, 108⟩,
  ⟨885, 788, 4, 8, 108⟩,
  ⟨885, 789, 4, 10, 112⟩,
  ⟨885, 800, 4, 10, 94⟩,
  ⟨885, 801, 4, 10, 104⟩,
  ⟨885, 804, 4, 10, 104⟩,
  ⟨885, 805, 4, 10, 108⟩,
  ⟨885, 832, 4, 10, 94⟩,
  ⟨885, 836, 4, 10, 104⟩,
  ⟨885, 848, 4, 10, 104⟩,
  ⟨885, 852, 4, 10, 108⟩]

theorem erdos1011PriceS10A6L7EdgeRange885Keys : erdos1011PriceS10A6L7EdgeRange885Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange885Domain 885 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange885Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange885Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange885 {R J : Nat}
    (hR : 885 ≤ R ∧ R < 886) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange885Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange885Keys erdos1011PriceS10A6L7EdgeRange885Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange885
