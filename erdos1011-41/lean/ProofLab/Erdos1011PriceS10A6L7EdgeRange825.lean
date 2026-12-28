import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange825Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange825Table : List Erdos1011PriceWitness := [
  ⟨825, 1, 8, 4, 46⟩,
  ⟨825, 8, 8, 6, 48⟩,
  ⟨825, 9, 6, 6, 74⟩,
  ⟨825, 16, 6, 8, 48⟩,
  ⟨825, 17, 6, 8, 74⟩,
  ⟨825, 32, 8, 6, 46⟩,
  ⟨825, 33, 6, 6, 76⟩,
  ⟨825, 40, 6, 6, 76⟩,
  ⟨825, 41, 6, 8, 90⟩,
  ⟨825, 256, 6, 8, 48⟩,
  ⟨825, 257, 6, 8, 74⟩,
  ⟨825, 264, 6, 8, 74⟩,
  ⟨825, 265, 6, 8, 88⟩,
  ⟨825, 272, 6, 8, 74⟩,
  ⟨825, 273, 6, 8, 90⟩,
  ⟨825, 288, 6, 8, 74⟩,
  ⟨825, 289, 6, 8, 90⟩,
  ⟨825, 296, 6, 8, 90⟩,
  ⟨825, 297, 6, 8, 96⟩,
  ⟨825, 512, 6, 8, 48⟩,
  ⟨825, 513, 6, 8, 74⟩,
  ⟨825, 520, 6, 8, 74⟩,
  ⟨825, 521, 6, 8, 88⟩,
  ⟨825, 528, 6, 8, 74⟩,
  ⟨825, 529, 6, 8, 90⟩,
  ⟨825, 544, 6, 8, 74⟩,
  ⟨825, 545, 6, 8, 90⟩,
  ⟨825, 552, 6, 8, 90⟩,
  ⟨825, 553, 6, 8, 96⟩,
  ⟨825, 768, 6, 8, 74⟩,
  ⟨825, 769, 6, 8, 90⟩,
  ⟨825, 776, 6, 10, 90⟩,
  ⟨825, 777, 6, 10, 94⟩,
  ⟨825, 784, 4, 10, 86⟩,
  ⟨825, 785, 4, 10, 92⟩,
  ⟨825, 800, 6, 10, 90⟩,
  ⟨825, 801, 6, 10, 96⟩,
  ⟨825, 808, 4, 10, 96⟩,
  ⟨825, 809, 6, 10, 92⟩,
  ⟨826, 2, 8, 4, 46⟩,
  ⟨826, 8, 8, 6, 46⟩,
  ⟨826, 10, 6, 6, 76⟩,
  ⟨826, 16, 6, 8, 48⟩,
  ⟨826, 18, 6, 8, 74⟩,
  ⟨826, 32, 8, 6, 48⟩,
  ⟨826, 34, 6, 6, 74⟩,
  ⟨826, 40, 6, 6, 76⟩,
  ⟨826, 42, 6, 8, 90⟩,
  ⟨826, 256, 6, 8, 48⟩,
  ⟨826, 258, 6, 8, 74⟩,
  ⟨826, 264, 6, 8, 74⟩,
  ⟨826, 266, 6, 8, 90⟩,
  ⟨826, 272, 6, 8, 74⟩,
  ⟨826, 274, 6, 8, 90⟩,
  ⟨826, 288, 6, 8, 74⟩,
  ⟨826, 290, 6, 8, 88⟩,
  ⟨826, 296, 6, 8, 90⟩,
  ⟨826, 298, 6, 8, 96⟩,
  ⟨826, 512, 6, 8, 48⟩,
  ⟨826, 514, 6, 8, 74⟩,
  ⟨826, 520, 6, 8, 74⟩,
  ⟨826, 522, 6, 8, 90⟩,
  ⟨826, 528, 6, 8, 74⟩,
  ⟨826, 530, 6, 8, 90⟩,
  ⟨826, 544, 6, 8, 74⟩,
  ⟨826, 546, 6, 8, 88⟩,
  ⟨826, 552, 6, 8, 90⟩,
  ⟨826, 554, 6, 8, 96⟩,
  ⟨826, 768, 6, 8, 74⟩,
  ⟨826, 770, 6, 8, 90⟩,
  ⟨826, 776, 6, 10, 90⟩,
  ⟨826, 778, 6, 10, 96⟩,
  ⟨826, 784, 4, 10, 86⟩,
  ⟨826, 786, 4, 10, 92⟩,
  ⟨826, 800, 6, 10, 90⟩,
  ⟨826, 802, 6, 10, 94⟩,
  ⟨826, 808, 4, 10, 96⟩,
  ⟨826, 810, 6, 10, 92⟩]

theorem erdos1011PriceS10A6L7EdgeRange825Keys : erdos1011PriceS10A6L7EdgeRange825Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange825Domain 825 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange825Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange825Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange825 {R J : Nat}
    (hR : 825 ≤ R ∧ R < 827) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange825Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange825Keys erdos1011PriceS10A6L7EdgeRange825Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange825
