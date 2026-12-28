import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange827Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange827Table : List Erdos1011PriceWitness := [
  ⟨827, 1, 6, 4, 48⟩,
  ⟨827, 2, 6, 4, 48⟩,
  ⟨827, 8, 6, 4, 48⟩,
  ⟨827, 9, 6, 6, 78⟩,
  ⟨827, 10, 6, 6, 80⟩,
  ⟨827, 16, 6, 6, 48⟩,
  ⟨827, 17, 6, 6, 80⟩,
  ⟨827, 18, 6, 6, 80⟩,
  ⟨827, 32, 6, 4, 48⟩,
  ⟨827, 33, 6, 6, 80⟩,
  ⟨827, 34, 6, 6, 78⟩,
  ⟨827, 40, 6, 6, 78⟩,
  ⟨827, 41, 6, 6, 100⟩,
  ⟨827, 42, 6, 6, 100⟩,
  ⟨827, 256, 6, 6, 48⟩,
  ⟨827, 257, 6, 6, 80⟩,
  ⟨827, 258, 6, 6, 80⟩,
  ⟨827, 264, 6, 6, 80⟩,
  ⟨827, 265, 4, 8, 98⟩,
  ⟨827, 266, 4, 8, 100⟩,
  ⟨827, 272, 4, 8, 76⟩,
  ⟨827, 273, 4, 8, 92⟩,
  ⟨827, 274, 4, 8, 92⟩,
  ⟨827, 288, 6, 6, 80⟩,
  ⟨827, 289, 4, 8, 100⟩,
  ⟨827, 290, 4, 8, 98⟩,
  ⟨827, 296, 4, 8, 98⟩,
  ⟨827, 297, 4, 8, 108⟩,
  ⟨827, 298, 4, 8, 108⟩,
  ⟨827, 512, 6, 6, 48⟩,
  ⟨827, 513, 6, 6, 80⟩,
  ⟨827, 514, 6, 6, 80⟩,
  ⟨827, 520, 6, 6, 80⟩,
  ⟨827, 521, 4, 8, 98⟩,
  ⟨827, 522, 4, 8, 100⟩,
  ⟨827, 528, 4, 8, 76⟩,
  ⟨827, 529, 4, 8, 92⟩,
  ⟨827, 530, 4, 8, 92⟩,
  ⟨827, 544, 6, 6, 80⟩,
  ⟨827, 545, 4, 8, 100⟩,
  ⟨827, 546, 4, 8, 98⟩,
  ⟨827, 552, 4, 8, 98⟩,
  ⟨827, 553, 4, 8, 108⟩,
  ⟨827, 554, 4, 8, 108⟩,
  ⟨827, 768, 4, 8, 76⟩,
  ⟨827, 769, 4, 8, 92⟩,
  ⟨827, 770, 4, 8, 92⟩,
  ⟨827, 776, 4, 8, 92⟩,
  ⟨827, 777, 4, 8, 102⟩,
  ⟨827, 778, 4, 10, 104⟩,
  ⟨827, 784, 4, 10, 88⟩,
  ⟨827, 785, 3, 10, 97⟩,
  ⟨827, 786, 3, 10, 97⟩,
  ⟨827, 800, 4, 8, 92⟩,
  ⟨827, 801, 4, 10, 104⟩,
  ⟨827, 802, 4, 8, 102⟩,
  ⟨827, 808, 4, 8, 102⟩,
  ⟨827, 809, 4, 10, 106⟩,
  ⟨827, 810, 4, 10, 106⟩]

theorem erdos1011PriceS10A6L7EdgeRange827Keys : erdos1011PriceS10A6L7EdgeRange827Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange827Domain 827 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange827Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange827Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange827 {R J : Nat}
    (hR : 827 ≤ R ∧ R < 828) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange827Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange827Keys erdos1011PriceS10A6L7EdgeRange827Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange827
