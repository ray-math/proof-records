import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange809Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange809Table : List Erdos1011PriceWitness := [
  ⟨809, 1, 10, 6, 48⟩,
  ⟨809, 8, 10, 6, 48⟩,
  ⟨809, 9, 8, 8, 76⟩,
  ⟨809, 32, 8, 10, 50⟩,
  ⟨809, 33, 8, 10, 76⟩,
  ⟨809, 40, 8, 10, 76⟩,
  ⟨809, 41, 8, 10, 86⟩,
  ⟨809, 256, 8, 10, 50⟩,
  ⟨809, 257, 8, 10, 76⟩,
  ⟨809, 264, 8, 10, 76⟩,
  ⟨809, 265, 8, 10, 86⟩,
  ⟨809, 288, 8, 10, 76⟩,
  ⟨809, 289, 8, 10, 88⟩,
  ⟨809, 296, 8, 10, 88⟩,
  ⟨809, 297, 8, 12, 84⟩,
  ⟨809, 512, 8, 10, 50⟩,
  ⟨809, 513, 8, 10, 76⟩,
  ⟨809, 520, 8, 10, 76⟩,
  ⟨809, 521, 8, 10, 86⟩,
  ⟨809, 544, 8, 10, 76⟩,
  ⟨809, 545, 8, 10, 88⟩,
  ⟨809, 552, 8, 10, 88⟩,
  ⟨809, 553, 8, 12, 84⟩,
  ⟨809, 768, 8, 10, 76⟩,
  ⟨809, 769, 8, 10, 88⟩,
  ⟨809, 776, 8, 10, 88⟩,
  ⟨809, 777, 8, 12, 84⟩,
  ⟨809, 800, 6, 12, 80⟩,
  ⟨809, 801, 4, 12, 80⟩,
  ⟨809, 808, 4, 12, 80⟩,
  ⟨809, 809, 0, 12, 70⟩,
  ⟨810, 2, 10, 6, 48⟩,
  ⟨810, 8, 10, 6, 48⟩,
  ⟨810, 10, 8, 8, 76⟩,
  ⟨810, 32, 8, 10, 50⟩,
  ⟨810, 34, 8, 10, 76⟩,
  ⟨810, 40, 8, 10, 76⟩,
  ⟨810, 42, 8, 10, 86⟩,
  ⟨810, 256, 8, 10, 50⟩,
  ⟨810, 258, 8, 10, 76⟩,
  ⟨810, 264, 8, 10, 76⟩,
  ⟨810, 266, 8, 10, 86⟩,
  ⟨810, 288, 8, 10, 76⟩,
  ⟨810, 290, 8, 10, 88⟩,
  ⟨810, 296, 8, 10, 88⟩,
  ⟨810, 298, 8, 12, 84⟩,
  ⟨810, 512, 8, 10, 50⟩,
  ⟨810, 514, 8, 10, 76⟩,
  ⟨810, 520, 8, 10, 76⟩,
  ⟨810, 522, 8, 10, 86⟩,
  ⟨810, 544, 8, 10, 76⟩,
  ⟨810, 546, 8, 10, 88⟩,
  ⟨810, 552, 8, 10, 88⟩,
  ⟨810, 554, 8, 12, 84⟩,
  ⟨810, 768, 8, 10, 76⟩,
  ⟨810, 770, 8, 10, 88⟩,
  ⟨810, 776, 8, 10, 88⟩,
  ⟨810, 778, 8, 12, 84⟩,
  ⟨810, 800, 6, 12, 80⟩,
  ⟨810, 802, 4, 12, 80⟩,
  ⟨810, 808, 4, 12, 80⟩,
  ⟨810, 810, 0, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange809Keys : erdos1011PriceS10A7L5EdgeRange809Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange809Domain 809 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange809Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange809Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange809 {R J : Nat}
    (hR : 809 ≤ R ∧ R < 811) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange809Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange809Keys erdos1011PriceS10A7L5EdgeRange809Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange809
