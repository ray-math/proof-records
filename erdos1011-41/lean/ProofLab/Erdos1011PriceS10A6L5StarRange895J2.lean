import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange895J2Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (842 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange895J2Table : List Erdos1011PriceWitness := [
  ⟨895, 842, 2, 10, 114⟩,
  ⟨895, 848, 3, 8, 102⟩,
  ⟨895, 850, 2, 10, 114⟩,
  ⟨895, 852, 2, 10, 114⟩,
  ⟨895, 864, 2, 10, 100⟩,
  ⟨895, 865, 2, 10, 106⟩,
  ⟨895, 866, 2, 10, 106⟩,
  ⟨895, 868, 2, 10, 106⟩,
  ⟨895, 869, 0, 12, 110⟩,
  ⟨895, 872, 2, 10, 106⟩,
  ⟨895, 873, 0, 12, 110⟩,
  ⟨895, 874, 0, 12, 110⟩,
  ⟨895, 880, 2, 10, 106⟩,
  ⟨895, 882, 0, 12, 110⟩,
  ⟨895, 884, 0, 12, 110⟩]

theorem erdos1011PriceS10A6L5StarRange895J2Keys : erdos1011PriceS10A6L5StarRange895J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange895J2Domain 895 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange895J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange895J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange895J2 {R J : Nat}
    (hR : 895 ≤ R ∧ R < 896) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 842 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange895J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange895J2Keys erdos1011PriceS10A6L5StarRange895J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange895J2
