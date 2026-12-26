import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange829Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange829Table : List Erdos1011PriceWitness := [
  ⟨829, 1, 6, 2, 48⟩,
  ⟨829, 4, 6, 4, 50⟩,
  ⟨829, 5, 6, 4, 80⟩,
  ⟨829, 8, 6, 6, 50⟩,
  ⟨829, 9, 6, 6, 80⟩,
  ⟨829, 16, 6, 6, 50⟩,
  ⟨829, 17, 6, 6, 80⟩,
  ⟨829, 20, 6, 6, 82⟩,
  ⟨829, 21, 6, 6, 102⟩,
  ⟨829, 32, 6, 4, 50⟩,
  ⟨829, 33, 6, 4, 80⟩,
  ⟨829, 36, 6, 6, 80⟩,
  ⟨829, 37, 6, 6, 100⟩,
  ⟨829, 40, 6, 6, 82⟩,
  ⟨829, 41, 6, 6, 102⟩,
  ⟨829, 256, 6, 6, 50⟩,
  ⟨829, 257, 6, 6, 80⟩,
  ⟨829, 260, 6, 6, 82⟩,
  ⟨829, 261, 6, 6, 102⟩,
  ⟨829, 264, 5, 8, 82⟩,
  ⟨829, 265, 4, 8, 100⟩,
  ⟨829, 272, 5, 8, 82⟩,
  ⟨829, 273, 4, 8, 100⟩,
  ⟨829, 276, 4, 8, 100⟩,
  ⟨829, 277, 4, 8, 110⟩,
  ⟨829, 288, 6, 6, 82⟩,
  ⟨829, 289, 6, 6, 102⟩,
  ⟨829, 292, 5, 8, 102⟩,
  ⟨829, 293, 5, 8, 112⟩,
  ⟨829, 296, 4, 8, 100⟩,
  ⟨829, 297, 4, 8, 110⟩,
  ⟨829, 512, 6, 6, 50⟩,
  ⟨829, 513, 6, 6, 80⟩,
  ⟨829, 516, 6, 6, 82⟩,
  ⟨829, 517, 6, 6, 102⟩,
  ⟨829, 520, 5, 8, 82⟩,
  ⟨829, 521, 4, 8, 100⟩,
  ⟨829, 528, 5, 8, 82⟩,
  ⟨829, 529, 4, 8, 100⟩,
  ⟨829, 532, 4, 8, 100⟩,
  ⟨829, 533, 4, 8, 110⟩,
  ⟨829, 544, 6, 6, 82⟩,
  ⟨829, 545, 6, 6, 102⟩,
  ⟨829, 548, 5, 8, 102⟩,
  ⟨829, 549, 5, 8, 112⟩,
  ⟨829, 552, 4, 8, 100⟩,
  ⟨829, 553, 4, 8, 110⟩,
  ⟨829, 768, 4, 8, 82⟩,
  ⟨829, 769, 4, 8, 98⟩,
  ⟨829, 772, 4, 8, 98⟩,
  ⟨829, 773, 4, 8, 108⟩,
  ⟨829, 776, 4, 10, 94⟩,
  ⟨829, 777, 4, 10, 104⟩,
  ⟨829, 784, 4, 10, 94⟩,
  ⟨829, 785, 4, 10, 104⟩,
  ⟨829, 788, 4, 10, 104⟩,
  ⟨829, 789, 4, 10, 108⟩,
  ⟨829, 800, 4, 8, 98⟩,
  ⟨829, 801, 4, 8, 108⟩,
  ⟨829, 804, 4, 8, 108⟩,
  ⟨829, 805, 4, 10, 112⟩,
  ⟨829, 808, 4, 10, 104⟩,
  ⟨829, 809, 4, 10, 108⟩]

theorem erdos1011PriceS10A6L7EdgeRange829Keys : erdos1011PriceS10A6L7EdgeRange829Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange829Domain 829 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange829Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange829Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange829 {R J : Nat}
    (hR : 829 ≤ R ∧ R < 830) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange829Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange829Keys erdos1011PriceS10A6L7EdgeRange829Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange829
