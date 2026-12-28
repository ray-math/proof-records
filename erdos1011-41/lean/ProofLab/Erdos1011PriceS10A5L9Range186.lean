import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range186Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range186Table : List Erdos1011PriceWitness := [
  ⟨186, 2, 8, 6, 44⟩,
  ⟨186, 8, 8, 8, 44⟩,
  ⟨186, 10, 8, 8, 70⟩,
  ⟨186, 16, 8, 10, 42⟩,
  ⟨186, 18, 6, 10, 66⟩,
  ⟨186, 32, 8, 8, 44⟩,
  ⟨186, 34, 8, 8, 68⟩,
  ⟨186, 40, 8, 8, 68⟩,
  ⟨186, 42, 8, 8, 80⟩,
  ⟨186, 128, 8, 6, 44⟩,
  ⟨186, 130, 8, 6, 68⟩,
  ⟨186, 136, 8, 8, 68⟩,
  ⟨186, 138, 8, 8, 78⟩,
  ⟨186, 144, 6, 10, 66⟩,
  ⟨186, 146, 6, 10, 74⟩,
  ⟨186, 160, 8, 8, 70⟩,
  ⟨186, 162, 8, 8, 78⟩,
  ⟨186, 168, 8, 8, 80⟩,
  ⟨186, 170, 8, 10, 76⟩,
  ⟨187, 1, 8, 6, 50⟩,
  ⟨187, 2, 8, 6, 50⟩,
  ⟨187, 8, 8, 6, 50⟩,
  ⟨187, 9, 6, 8, 80⟩,
  ⟨187, 10, 6, 8, 82⟩,
  ⟨187, 16, 6, 8, 48⟩,
  ⟨187, 17, 6, 8, 74⟩,
  ⟨187, 18, 6, 8, 74⟩,
  ⟨187, 32, 8, 6, 50⟩,
  ⟨187, 33, 6, 8, 80⟩,
  ⟨187, 34, 6, 8, 80⟩,
  ⟨187, 40, 6, 8, 80⟩,
  ⟨187, 41, 6, 8, 92⟩,
  ⟨187, 42, 6, 8, 96⟩,
  ⟨187, 128, 8, 4, 48⟩,
  ⟨187, 129, 6, 6, 82⟩,
  ⟨187, 130, 6, 6, 80⟩,
  ⟨187, 136, 6, 6, 80⟩,
  ⟨187, 137, 6, 8, 94⟩,
  ⟨187, 138, 6, 8, 96⟩,
  ⟨187, 144, 6, 8, 74⟩,
  ⟨187, 145, 6, 8, 90⟩,
  ⟨187, 146, 6, 8, 88⟩,
  ⟨187, 160, 6, 6, 82⟩,
  ⟨187, 161, 6, 8, 96⟩,
  ⟨187, 162, 6, 8, 94⟩,
  ⟨187, 168, 6, 8, 94⟩,
  ⟨187, 169, 6, 8, 98⟩,
  ⟨187, 170, 6, 8, 100⟩,
  ⟨188, 4, 8, 8, 44⟩,
  ⟨188, 8, 8, 8, 44⟩,
  ⟨188, 16, 8, 8, 44⟩,
  ⟨188, 20, 8, 10, 70⟩,
  ⟨188, 32, 8, 6, 44⟩,
  ⟨188, 36, 8, 8, 68⟩,
  ⟨188, 40, 8, 8, 70⟩,
  ⟨188, 128, 8, 6, 42⟩,
  ⟨188, 132, 8, 8, 68⟩,
  ⟨188, 136, 8, 8, 68⟩,
  ⟨188, 144, 8, 8, 68⟩,
  ⟨188, 148, 8, 10, 80⟩,
  ⟨188, 160, 8, 8, 68⟩,
  ⟨188, 164, 8, 8, 78⟩,
  ⟨188, 168, 8, 10, 80⟩]

theorem erdos1011PriceS10A5L9Range186Keys : erdos1011PriceS10A5L9Range186Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range186Domain 186 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range186Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range186Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range186 {R J : Nat}
    (hR : 186 ≤ R ∧ R < 189) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range186Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range186Keys erdos1011PriceS10A5L9Range186Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range186
