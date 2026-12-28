import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange855Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange855Table : List Erdos1011PriceWitness := [
  ⟨855, 1, 6, 6, 50⟩,
  ⟨855, 2, 6, 6, 50⟩,
  ⟨855, 4, 6, 4, 50⟩,
  ⟨855, 5, 6, 6, 82⟩,
  ⟨855, 16, 6, 2, 48⟩,
  ⟨855, 17, 6, 6, 80⟩,
  ⟨855, 18, 6, 6, 80⟩,
  ⟨855, 20, 6, 4, 80⟩,
  ⟨855, 21, 6, 6, 102⟩,
  ⟨855, 64, 6, 4, 50⟩,
  ⟨855, 66, 6, 6, 82⟩,
  ⟨855, 68, 6, 6, 80⟩,
  ⟨855, 80, 6, 4, 80⟩,
  ⟨855, 82, 6, 6, 102⟩,
  ⟨855, 84, 6, 6, 100⟩,
  ⟨855, 256, 6, 6, 50⟩,
  ⟨855, 257, 5, 8, 82⟩,
  ⟨855, 258, 5, 8, 82⟩,
  ⟨855, 260, 6, 6, 82⟩,
  ⟨855, 261, 4, 8, 100⟩,
  ⟨855, 272, 6, 6, 80⟩,
  ⟨855, 273, 4, 8, 100⟩,
  ⟨855, 274, 4, 8, 100⟩,
  ⟨855, 276, 6, 6, 102⟩,
  ⟨855, 277, 4, 8, 110⟩,
  ⟨855, 320, 6, 6, 82⟩,
  ⟨855, 322, 4, 8, 100⟩,
  ⟨855, 324, 5, 8, 102⟩,
  ⟨855, 336, 6, 6, 102⟩,
  ⟨855, 338, 4, 8, 110⟩,
  ⟨855, 340, 5, 8, 112⟩,
  ⟨855, 512, 6, 6, 50⟩,
  ⟨855, 513, 5, 8, 82⟩,
  ⟨855, 514, 5, 8, 82⟩,
  ⟨855, 516, 6, 6, 82⟩,
  ⟨855, 517, 4, 8, 100⟩,
  ⟨855, 528, 6, 6, 80⟩,
  ⟨855, 529, 4, 8, 100⟩,
  ⟨855, 530, 4, 8, 100⟩,
  ⟨855, 532, 6, 6, 102⟩,
  ⟨855, 533, 4, 8, 110⟩,
  ⟨855, 576, 6, 6, 82⟩,
  ⟨855, 578, 4, 8, 100⟩,
  ⟨855, 580, 5, 8, 102⟩,
  ⟨855, 592, 6, 6, 102⟩,
  ⟨855, 594, 4, 8, 110⟩,
  ⟨855, 596, 5, 8, 112⟩,
  ⟨855, 768, 4, 8, 82⟩,
  ⟨855, 769, 4, 10, 94⟩,
  ⟨855, 770, 4, 10, 94⟩,
  ⟨855, 772, 4, 8, 98⟩,
  ⟨855, 773, 4, 10, 104⟩,
  ⟨855, 784, 4, 8, 98⟩,
  ⟨855, 785, 4, 10, 104⟩,
  ⟨855, 786, 4, 10, 104⟩,
  ⟨855, 788, 4, 8, 108⟩,
  ⟨855, 789, 4, 10, 108⟩,
  ⟨855, 832, 4, 8, 98⟩,
  ⟨855, 834, 4, 10, 104⟩,
  ⟨855, 836, 4, 8, 108⟩,
  ⟨855, 848, 4, 8, 108⟩,
  ⟨855, 850, 4, 10, 108⟩,
  ⟨855, 852, 4, 10, 112⟩]

theorem erdos1011PriceS10A6L7EdgeRange855Keys : erdos1011PriceS10A6L7EdgeRange855Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange855Domain 855 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange855Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange855Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange855 {R J : Nat}
    (hR : 855 ≤ R ∧ R < 856) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange855Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange855Keys erdos1011PriceS10A6L7EdgeRange855Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange855
