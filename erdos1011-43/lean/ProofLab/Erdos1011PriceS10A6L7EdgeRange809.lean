import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange809Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange809Table : List Erdos1011PriceWitness := [
  ⟨809, 1, 8, 6, 48⟩,
  ⟨809, 8, 8, 6, 48⟩,
  ⟨809, 9, 8, 6, 72⟩,
  ⟨809, 32, 8, 6, 46⟩,
  ⟨809, 33, 8, 6, 72⟩,
  ⟨809, 40, 8, 6, 72⟩,
  ⟨809, 41, 8, 8, 80⟩,
  ⟨809, 256, 8, 10, 46⟩,
  ⟨809, 257, 8, 10, 72⟩,
  ⟨809, 264, 8, 10, 72⟩,
  ⟨809, 265, 8, 10, 82⟩,
  ⟨809, 288, 8, 8, 72⟩,
  ⟨809, 289, 8, 10, 82⟩,
  ⟨809, 296, 8, 10, 82⟩,
  ⟨809, 297, 8, 10, 76⟩,
  ⟨809, 512, 8, 10, 46⟩,
  ⟨809, 513, 8, 10, 72⟩,
  ⟨809, 520, 8, 10, 72⟩,
  ⟨809, 521, 8, 10, 82⟩,
  ⟨809, 544, 8, 8, 72⟩,
  ⟨809, 545, 8, 10, 82⟩,
  ⟨809, 552, 8, 10, 82⟩,
  ⟨809, 553, 8, 10, 76⟩,
  ⟨809, 768, 6, 10, 64⟩,
  ⟨809, 769, 4, 10, 74⟩,
  ⟨809, 776, 4, 10, 74⟩,
  ⟨809, 777, 4, 10, 68⟩,
  ⟨809, 800, 6, 10, 74⟩,
  ⟨809, 801, 4, 10, 74⟩,
  ⟨809, 808, 4, 10, 74⟩,
  ⟨809, 809, 0, 12, 60⟩,
  ⟨810, 2, 8, 6, 48⟩,
  ⟨810, 8, 8, 6, 46⟩,
  ⟨810, 10, 8, 6, 72⟩,
  ⟨810, 32, 8, 6, 48⟩,
  ⟨810, 34, 8, 6, 72⟩,
  ⟨810, 40, 8, 6, 72⟩,
  ⟨810, 42, 8, 8, 80⟩,
  ⟨810, 256, 8, 10, 46⟩,
  ⟨810, 258, 8, 10, 72⟩,
  ⟨810, 264, 8, 8, 72⟩,
  ⟨810, 266, 8, 10, 82⟩,
  ⟨810, 288, 8, 10, 72⟩,
  ⟨810, 290, 8, 10, 82⟩,
  ⟨810, 296, 8, 10, 82⟩,
  ⟨810, 298, 8, 10, 76⟩,
  ⟨810, 512, 8, 10, 46⟩,
  ⟨810, 514, 8, 10, 72⟩,
  ⟨810, 520, 8, 8, 72⟩,
  ⟨810, 522, 8, 10, 82⟩,
  ⟨810, 544, 8, 10, 72⟩,
  ⟨810, 546, 8, 10, 82⟩,
  ⟨810, 552, 8, 10, 82⟩,
  ⟨810, 554, 8, 10, 76⟩,
  ⟨810, 768, 6, 10, 64⟩,
  ⟨810, 770, 4, 10, 74⟩,
  ⟨810, 776, 6, 10, 74⟩,
  ⟨810, 778, 4, 10, 74⟩,
  ⟨810, 800, 4, 10, 74⟩,
  ⟨810, 802, 4, 10, 68⟩,
  ⟨810, 808, 4, 10, 74⟩,
  ⟨810, 810, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L7EdgeRange809Keys : erdos1011PriceS10A6L7EdgeRange809Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange809Domain 809 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange809Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange809Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange809 {R J : Nat}
    (hR : 809 ≤ R ∧ R < 811) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange809Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange809Keys erdos1011PriceS10A6L7EdgeRange809Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange809
