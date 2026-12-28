import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1014J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (672 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange1014J1Table : List Erdos1011PriceWitness := [
  ⟨1014, 672, 3, 8, 81⟩,
  ⟨1014, 674, 3, 8, 94⟩,
  ⟨1014, 676, 3, 8, 94⟩,
  ⟨1014, 704, 3, 7, 83⟩,
  ⟨1014, 706, 3, 8, 97⟩,
  ⟨1014, 708, 3, 7, 94⟩,
  ⟨1014, 720, 3, 7, 94⟩,
  ⟨1014, 722, 3, 8, 104⟩,
  ⟨1014, 724, 3, 8, 104⟩,
  ⟨1014, 768, 4, 6, 66⟩,
  ⟨1014, 770, 3, 7, 83⟩,
  ⟨1014, 772, 3, 7, 83⟩,
  ⟨1014, 784, 3, 7, 83⟩,
  ⟨1014, 786, 3, 7, 94⟩,
  ⟨1014, 788, 3, 8, 97⟩,
  ⟨1014, 800, 3, 8, 81⟩,
  ⟨1014, 802, 3, 8, 94⟩,
  ⟨1014, 804, 3, 8, 94⟩,
  ⟨1014, 832, 3, 7, 83⟩,
  ⟨1014, 834, 3, 8, 97⟩,
  ⟨1014, 836, 3, 7, 94⟩,
  ⟨1014, 848, 3, 7, 94⟩,
  ⟨1014, 850, 3, 8, 104⟩,
  ⟨1014, 852, 3, 8, 104⟩,
  ⟨1014, 896, 3, 8, 81⟩,
  ⟨1014, 898, 2, 10, 90⟩,
  ⟨1014, 900, 2, 10, 90⟩,
  ⟨1014, 912, 2, 8, 92⟩,
  ⟨1014, 914, 2, 10, 94⟩,
  ⟨1014, 916, 2, 10, 98⟩,
  ⟨1014, 928, 2, 10, 86⟩,
  ⟨1014, 930, 2, 10, 92⟩,
  ⟨1014, 932, 2, 10, 92⟩,
  ⟨1014, 960, 2, 8, 92⟩,
  ⟨1014, 962, 2, 10, 98⟩,
  ⟨1014, 964, 2, 10, 94⟩,
  ⟨1014, 976, 2, 10, 96⟩,
  ⟨1014, 978, 2, 10, 100⟩,
  ⟨1014, 980, 2, 10, 100⟩]

theorem erdos1011PriceS10A6L7EdgeRange1014J1Keys : erdos1011PriceS10A6L7EdgeRange1014J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1014J1Domain 1014 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1014J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1014J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1014J1 {R J : Nat}
    (hR : 1014 ≤ R ∧ R < 1015) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 672 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1014J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1014J1Keys erdos1011PriceS10A6L7EdgeRange1014J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1014J1
