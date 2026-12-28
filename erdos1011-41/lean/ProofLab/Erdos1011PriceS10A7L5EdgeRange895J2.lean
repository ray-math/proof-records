import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange895J2Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (842 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange895J2Table : List Erdos1011PriceWitness := [
  ⟨895, 842, 2, 10, 116⟩,
  ⟨895, 848, 3, 8, 102⟩,
  ⟨895, 850, 2, 10, 116⟩,
  ⟨895, 852, 2, 10, 116⟩,
  ⟨895, 864, 2, 10, 100⟩,
  ⟨895, 865, 2, 10, 110⟩,
  ⟨895, 866, 2, 10, 110⟩,
  ⟨895, 868, 2, 10, 110⟩,
  ⟨895, 869, 1, 12, 118⟩,
  ⟨895, 872, 2, 10, 110⟩,
  ⟨895, 873, 1, 12, 118⟩,
  ⟨895, 874, 1, 12, 118⟩,
  ⟨895, 880, 2, 10, 110⟩,
  ⟨895, 882, 1, 12, 118⟩,
  ⟨895, 884, 1, 12, 118⟩]

theorem erdos1011PriceS10A7L5EdgeRange895J2Keys : erdos1011PriceS10A7L5EdgeRange895J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange895J2Domain 895 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange895J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange895J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange895J2 {R J : Nat}
    (hR : 895 ≤ R ∧ R < 896) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 842 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange895J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange895J2Keys erdos1011PriceS10A7L5EdgeRange895J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange895J2
