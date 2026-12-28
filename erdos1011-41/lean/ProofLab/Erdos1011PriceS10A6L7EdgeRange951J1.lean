import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange951J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (657 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange951J1Table : List Erdos1011PriceWitness := [
  ⟨951, 657, 3, 7, 94⟩,
  ⟨951, 658, 3, 8, 94⟩,
  ⟨951, 660, 3, 8, 97⟩,
  ⟨951, 661, 3, 8, 104⟩,
  ⟨951, 672, 3, 7, 83⟩,
  ⟨951, 673, 3, 8, 97⟩,
  ⟨951, 674, 3, 8, 94⟩,
  ⟨951, 676, 3, 7, 94⟩,
  ⟨951, 677, 3, 8, 104⟩,
  ⟨951, 768, 4, 6, 66⟩,
  ⟨951, 769, 3, 7, 83⟩,
  ⟨951, 770, 3, 8, 81⟩,
  ⟨951, 772, 3, 7, 83⟩,
  ⟨951, 773, 3, 7, 94⟩,
  ⟨951, 784, 3, 7, 83⟩,
  ⟨951, 785, 3, 7, 94⟩,
  ⟨951, 786, 3, 8, 94⟩,
  ⟨951, 788, 3, 8, 97⟩,
  ⟨951, 789, 3, 8, 104⟩,
  ⟨951, 800, 3, 7, 83⟩,
  ⟨951, 801, 3, 8, 97⟩,
  ⟨951, 802, 3, 8, 94⟩,
  ⟨951, 804, 3, 7, 94⟩,
  ⟨951, 805, 3, 8, 104⟩,
  ⟨951, 896, 3, 8, 81⟩,
  ⟨951, 897, 2, 8, 92⟩,
  ⟨951, 898, 2, 10, 86⟩,
  ⟨951, 900, 2, 8, 92⟩,
  ⟨951, 901, 2, 10, 96⟩,
  ⟨951, 912, 2, 10, 90⟩,
  ⟨951, 913, 2, 10, 94⟩,
  ⟨951, 914, 2, 10, 92⟩,
  ⟨951, 916, 2, 10, 98⟩,
  ⟨951, 917, 2, 10, 100⟩,
  ⟨951, 928, 2, 10, 90⟩,
  ⟨951, 929, 2, 10, 98⟩,
  ⟨951, 930, 2, 10, 92⟩,
  ⟨951, 932, 2, 10, 94⟩,
  ⟨951, 933, 2, 10, 100⟩]

theorem erdos1011PriceS10A6L7EdgeRange951J1Keys : erdos1011PriceS10A6L7EdgeRange951J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange951J1Domain 951 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange951J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange951J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange951J1 {R J : Nat}
    (hR : 951 ≤ R ∧ R < 952) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 657 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange951J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange951J1Keys erdos1011PriceS10A6L7EdgeRange951J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange951J1
