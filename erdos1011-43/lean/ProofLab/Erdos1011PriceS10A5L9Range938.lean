import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range938Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range938Table : List Erdos1011PriceWitness := [
  ⟨938, 2, 8, 4, 48⟩,
  ⟨938, 8, 8, 4, 48⟩,
  ⟨938, 10, 6, 6, 76⟩,
  ⟨938, 32, 8, 4, 48⟩,
  ⟨938, 34, 6, 4, 76⟩,
  ⟨938, 40, 6, 6, 76⟩,
  ⟨938, 42, 6, 6, 88⟩,
  ⟨938, 128, 8, 6, 50⟩,
  ⟨938, 130, 6, 6, 76⟩,
  ⟨938, 136, 6, 6, 76⟩,
  ⟨938, 138, 6, 6, 88⟩,
  ⟨938, 160, 6, 6, 78⟩,
  ⟨938, 162, 6, 6, 90⟩,
  ⟨938, 168, 6, 6, 92⟩,
  ⟨938, 170, 6, 6, 94⟩,
  ⟨938, 256, 8, 6, 50⟩,
  ⟨938, 258, 6, 6, 78⟩,
  ⟨938, 264, 6, 6, 76⟩,
  ⟨938, 266, 6, 6, 92⟩,
  ⟨938, 288, 6, 6, 76⟩,
  ⟨938, 290, 6, 6, 90⟩,
  ⟨938, 296, 6, 6, 88⟩,
  ⟨938, 298, 6, 6, 94⟩,
  ⟨938, 512, 6, 8, 44⟩,
  ⟨938, 514, 6, 8, 70⟩,
  ⟨938, 520, 6, 8, 70⟩,
  ⟨938, 522, 4, 8, 84⟩,
  ⟨938, 544, 6, 8, 70⟩,
  ⟨938, 546, 4, 8, 84⟩,
  ⟨938, 552, 4, 8, 84⟩,
  ⟨938, 554, 4, 8, 86⟩,
  ⟨938, 640, 4, 8, 68⟩,
  ⟨938, 642, 4, 8, 78⟩,
  ⟨938, 648, 4, 8, 78⟩,
  ⟨938, 650, 4, 8, 80⟩,
  ⟨938, 672, 4, 8, 80⟩,
  ⟨938, 674, 4, 8, 82⟩,
  ⟨938, 680, 4, 8, 84⟩,
  ⟨938, 682, 4, 8, 80⟩,
  ⟨938, 768, 4, 8, 68⟩,
  ⟨938, 770, 4, 8, 80⟩,
  ⟨938, 776, 4, 8, 78⟩,
  ⟨938, 778, 4, 8, 84⟩,
  ⟨938, 800, 4, 8, 78⟩,
  ⟨938, 802, 4, 8, 82⟩,
  ⟨938, 808, 4, 8, 80⟩,
  ⟨938, 810, 4, 8, 80⟩]

theorem erdos1011PriceS10A5L9Range938Keys : erdos1011PriceS10A5L9Range938Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range938Domain 938 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range938Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range938Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range938 {R J : Nat}
    (hR : 938 ≤ R ∧ R < 939) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range938Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range938Keys erdos1011PriceS10A5L9Range938Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range938
