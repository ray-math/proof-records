import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range1021J1Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (640 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range1021J1Table : List Erdos1011PriceWitness := [
  ⟨1021, 640, 3, 5, 58⟩,
  ⟨1021, 641, 3, 5, 76⟩,
  ⟨1021, 644, 3, 5, 76⟩,
  ⟨1021, 645, 3, 6, 93⟩,
  ⟨1021, 648, 2, 6, 76⟩,
  ⟨1021, 649, 2, 6, 90⟩,
  ⟨1021, 656, 2, 6, 78⟩,
  ⟨1021, 657, 2, 6, 92⟩,
  ⟨1021, 660, 2, 6, 92⟩,
  ⟨1021, 661, 2, 8, 104⟩,
  ⟨1021, 672, 3, 6, 79⟩,
  ⟨1021, 673, 2, 8, 94⟩,
  ⟨1021, 676, 2, 6, 94⟩,
  ⟨1021, 677, 2, 8, 104⟩,
  ⟨1021, 680, 2, 8, 88⟩,
  ⟨1021, 681, 2, 8, 98⟩,
  ⟨1021, 768, 3, 5, 58⟩,
  ⟨1021, 772, 3, 5, 76⟩,
  ⟨1021, 776, 2, 6, 74⟩,
  ⟨1021, 784, 2, 6, 76⟩,
  ⟨1021, 788, 2, 6, 90⟩,
  ⟨1021, 800, 2, 6, 74⟩,
  ⟨1021, 804, 2, 6, 86⟩,
  ⟨1021, 808, 2, 8, 84⟩,
  ⟨1021, 832, 2, 6, 78⟩,
  ⟨1021, 836, 2, 8, 90⟩,
  ⟨1021, 840, 2, 8, 84⟩,
  ⟨1021, 848, 2, 8, 88⟩,
  ⟨1021, 852, 2, 8, 98⟩]

theorem erdos1011PriceS10A5L9Range1021J1Keys : erdos1011PriceS10A5L9Range1021J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range1021J1Domain 1021 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range1021J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range1021J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range1021J1 {R J : Nat}
    (hR : 1021 ≤ R ∧ R < 1022) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hJrange : 640 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L9Range1021J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range1021J1Keys erdos1011PriceS10A5L9Range1021J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range1021J1
