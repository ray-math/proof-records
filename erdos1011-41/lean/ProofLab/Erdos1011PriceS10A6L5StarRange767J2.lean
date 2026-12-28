import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange767J2Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (714 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange767J2Table : List Erdos1011PriceWitness := [
  ⟨767, 714, 2, 10, 114⟩,
  ⟨767, 720, 3, 8, 102⟩,
  ⟨767, 722, 2, 10, 114⟩,
  ⟨767, 724, 2, 10, 114⟩,
  ⟨767, 736, 2, 10, 100⟩,
  ⟨767, 737, 2, 10, 106⟩,
  ⟨767, 738, 2, 10, 106⟩,
  ⟨767, 740, 2, 10, 106⟩,
  ⟨767, 741, 0, 12, 110⟩,
  ⟨767, 744, 2, 10, 106⟩,
  ⟨767, 745, 0, 12, 110⟩,
  ⟨767, 746, 0, 12, 110⟩,
  ⟨767, 752, 2, 10, 106⟩,
  ⟨767, 754, 0, 12, 110⟩,
  ⟨767, 756, 0, 12, 110⟩]

theorem erdos1011PriceS10A6L5StarRange767J2Keys : erdos1011PriceS10A6L5StarRange767J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange767J2Domain 767 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange767J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange767J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange767J2 {R J : Nat}
    (hR : 767 ≤ R ∧ R < 768) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 714 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange767J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange767J2Keys erdos1011PriceS10A6L5StarRange767J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange767J2
