import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range361Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range361Table : List Erdos1011PriceWitness := [
  ⟨361, 1, 8, 8, 42⟩,
  ⟨361, 8, 8, 6, 42⟩,
  ⟨361, 9, 6, 8, 66⟩,
  ⟨361, 32, 8, 8, 42⟩,
  ⟨361, 33, 6, 8, 66⟩,
  ⟨361, 40, 8, 8, 68⟩,
  ⟨361, 41, 6, 10, 74⟩,
  ⟨361, 64, 8, 8, 42⟩,
  ⟨361, 65, 6, 8, 66⟩,
  ⟨361, 72, 8, 8, 66⟩,
  ⟨361, 73, 6, 8, 72⟩,
  ⟨361, 256, 8, 8, 42⟩,
  ⟨361, 264, 8, 8, 66⟩,
  ⟨361, 288, 8, 8, 66⟩,
  ⟨361, 296, 8, 8, 78⟩,
  ⟨361, 320, 8, 8, 70⟩,
  ⟨361, 328, 8, 8, 80⟩,
  ⟨362, 2, 8, 6, 44⟩,
  ⟨362, 8, 8, 6, 44⟩,
  ⟨362, 10, 8, 8, 68⟩,
  ⟨362, 32, 8, 8, 44⟩,
  ⟨362, 34, 8, 8, 68⟩,
  ⟨362, 40, 8, 8, 70⟩,
  ⟨362, 42, 6, 8, 80⟩,
  ⟨362, 64, 8, 8, 44⟩,
  ⟨362, 66, 8, 8, 68⟩,
  ⟨362, 72, 8, 8, 68⟩,
  ⟨362, 74, 6, 8, 76⟩,
  ⟨362, 256, 8, 6, 44⟩,
  ⟨362, 258, 8, 8, 68⟩,
  ⟨362, 264, 8, 6, 68⟩,
  ⟨362, 266, 8, 8, 76⟩,
  ⟨362, 288, 8, 8, 68⟩,
  ⟨362, 290, 6, 8, 76⟩,
  ⟨362, 296, 6, 8, 78⟩,
  ⟨362, 298, 8, 8, 74⟩,
  ⟨362, 320, 8, 8, 70⟩,
  ⟨362, 322, 6, 8, 80⟩,
  ⟨362, 328, 6, 8, 78⟩,
  ⟨362, 330, 8, 8, 74⟩,
  ⟨363, 1, 6, 8, 48⟩,
  ⟨363, 2, 8, 6, 50⟩,
  ⟨363, 8, 8, 4, 48⟩,
  ⟨363, 9, 6, 8, 74⟩,
  ⟨363, 10, 6, 6, 82⟩,
  ⟨363, 32, 8, 6, 50⟩,
  ⟨363, 33, 6, 8, 74⟩,
  ⟨363, 34, 6, 8, 80⟩,
  ⟨363, 40, 6, 6, 82⟩,
  ⟨363, 41, 6, 8, 90⟩,
  ⟨363, 42, 6, 8, 96⟩,
  ⟨363, 64, 8, 6, 50⟩,
  ⟨363, 65, 6, 8, 74⟩,
  ⟨363, 66, 6, 8, 80⟩,
  ⟨363, 72, 6, 6, 80⟩,
  ⟨363, 73, 6, 8, 88⟩,
  ⟨363, 74, 6, 8, 94⟩,
  ⟨363, 256, 8, 6, 50⟩,
  ⟨363, 258, 6, 8, 80⟩,
  ⟨363, 264, 6, 6, 80⟩,
  ⟨363, 266, 6, 8, 94⟩,
  ⟨363, 288, 6, 8, 80⟩,
  ⟨363, 290, 6, 8, 92⟩,
  ⟨363, 296, 6, 8, 94⟩,
  ⟨363, 298, 6, 8, 98⟩,
  ⟨363, 320, 6, 8, 82⟩,
  ⟨363, 322, 6, 8, 96⟩,
  ⟨363, 328, 6, 8, 96⟩,
  ⟨363, 330, 6, 8, 100⟩]

theorem erdos1011PriceS10A5L9Range361Keys : erdos1011PriceS10A5L9Range361Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range361Domain 361 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range361Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range361Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range361 {R J : Nat}
    (hR : 361 ≤ R ∧ R < 364) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range361Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range361Keys erdos1011PriceS10A5L9Range361Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range361
