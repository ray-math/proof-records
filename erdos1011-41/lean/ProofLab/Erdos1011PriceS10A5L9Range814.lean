import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range814Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range814Table : List Erdos1011PriceWitness := [
  ⟨814, 2, 6, 6, 44⟩,
  ⟨814, 4, 6, 8, 42⟩,
  ⟨814, 8, 6, 6, 44⟩,
  ⟨814, 10, 6, 6, 68⟩,
  ⟨814, 32, 6, 4, 44⟩,
  ⟨814, 34, 6, 6, 68⟩,
  ⟨814, 36, 6, 8, 68⟩,
  ⟨814, 40, 6, 6, 70⟩,
  ⟨814, 42, 6, 6, 84⟩,
  ⟨814, 256, 6, 4, 44⟩,
  ⟨814, 258, 6, 6, 70⟩,
  ⟨814, 260, 6, 8, 68⟩,
  ⟨814, 264, 6, 6, 68⟩,
  ⟨814, 266, 6, 6, 84⟩,
  ⟨814, 288, 6, 4, 68⟩,
  ⟨814, 290, 6, 6, 82⟩,
  ⟨814, 292, 6, 8, 82⟩,
  ⟨814, 296, 6, 6, 82⟩,
  ⟨814, 298, 6, 8, 88⟩,
  ⟨814, 512, 6, 8, 42⟩,
  ⟨814, 514, 6, 8, 68⟩,
  ⟨814, 516, 4, 8, 64⟩,
  ⟨814, 520, 6, 8, 68⟩,
  ⟨814, 522, 4, 8, 82⟩,
  ⟨814, 544, 6, 8, 68⟩,
  ⟨814, 546, 6, 8, 82⟩,
  ⟨814, 548, 4, 8, 76⟩,
  ⟨814, 552, 6, 8, 84⟩,
  ⟨814, 554, 4, 8, 88⟩,
  ⟨814, 768, 6, 8, 68⟩,
  ⟨814, 770, 6, 8, 84⟩,
  ⟨814, 772, 4, 8, 76⟩,
  ⟨814, 776, 6, 8, 82⟩,
  ⟨814, 778, 4, 8, 88⟩,
  ⟨814, 800, 6, 8, 82⟩,
  ⟨814, 802, 6, 8, 86⟩,
  ⟨814, 804, 4, 8, 80⟩,
  ⟨814, 808, 6, 8, 86⟩,
  ⟨814, 810, 6, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range814Keys : erdos1011PriceS10A5L9Range814Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range814Domain 814 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range814Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range814Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range814 {R J : Nat}
    (hR : 814 ≤ R ∧ R < 815) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range814Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range814Keys erdos1011PriceS10A5L9Range814Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range814
