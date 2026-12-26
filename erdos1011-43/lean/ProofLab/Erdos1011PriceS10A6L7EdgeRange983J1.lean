import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange983J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (641 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange983J1Table : List Erdos1011PriceWitness := [
  ⟨983, 641, 3, 8, 86⟩,
  ⟨983, 642, 3, 8, 86⟩,
  ⟨983, 644, 3, 7, 88⟩,
  ⟨983, 645, 3, 8, 99⟩,
  ⟨983, 656, 4, 6, 86⟩,
  ⟨983, 657, 3, 8, 97⟩,
  ⟨983, 658, 3, 8, 97⟩,
  ⟨983, 660, 3, 7, 99⟩,
  ⟨983, 661, 3, 9, 106⟩,
  ⟨983, 704, 3, 7, 88⟩,
  ⟨983, 706, 3, 8, 99⟩,
  ⟨983, 708, 3, 7, 99⟩,
  ⟨983, 720, 3, 7, 99⟩,
  ⟨983, 722, 3, 9, 106⟩,
  ⟨983, 724, 3, 8, 107⟩,
  ⟨983, 768, 4, 6, 68⟩,
  ⟨983, 769, 3, 8, 86⟩,
  ⟨983, 770, 3, 8, 86⟩,
  ⟨983, 772, 3, 7, 88⟩,
  ⟨983, 773, 3, 8, 99⟩,
  ⟨983, 784, 4, 6, 86⟩,
  ⟨983, 785, 3, 8, 97⟩,
  ⟨983, 786, 3, 8, 97⟩,
  ⟨983, 788, 3, 7, 99⟩,
  ⟨983, 789, 3, 9, 106⟩,
  ⟨983, 832, 3, 7, 88⟩,
  ⟨983, 834, 3, 8, 99⟩,
  ⟨983, 836, 3, 7, 99⟩,
  ⟨983, 848, 3, 7, 99⟩,
  ⟨983, 850, 3, 9, 106⟩,
  ⟨983, 852, 3, 8, 107⟩,
  ⟨983, 896, 2, 8, 84⟩,
  ⟨983, 897, 2, 10, 88⟩,
  ⟨983, 898, 2, 10, 88⟩,
  ⟨983, 900, 2, 10, 92⟩,
  ⟨983, 901, 2, 10, 96⟩,
  ⟨983, 912, 2, 8, 94⟩,
  ⟨983, 913, 2, 10, 96⟩,
  ⟨983, 914, 2, 10, 96⟩,
  ⟨983, 916, 2, 10, 100⟩,
  ⟨983, 917, 1, 10, 102⟩,
  ⟨983, 960, 2, 10, 92⟩,
  ⟨983, 962, 2, 10, 96⟩,
  ⟨983, 964, 2, 10, 96⟩,
  ⟨983, 976, 2, 10, 100⟩,
  ⟨983, 978, 1, 10, 102⟩,
  ⟨983, 980, 2, 10, 102⟩]

theorem erdos1011PriceS10A6L7EdgeRange983J1Keys : erdos1011PriceS10A6L7EdgeRange983J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange983J1Domain 983 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange983J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange983J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange983J1 {R J : Nat}
    (hR : 983 ≤ R ∧ R < 984) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 641 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange983J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange983J1Keys erdos1011PriceS10A6L7EdgeRange983J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange983J1
