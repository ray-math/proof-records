import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange732Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange732Table : List Erdos1011PriceWitness := [
  ⟨732, 4, 8, 6, 48⟩,
  ⟨732, 8, 8, 8, 48⟩,
  ⟨732, 16, 8, 6, 48⟩,
  ⟨732, 20, 6, 8, 80⟩,
  ⟨732, 64, 8, 8, 48⟩,
  ⟨732, 68, 6, 8, 80⟩,
  ⟨732, 72, 6, 8, 80⟩,
  ⟨732, 80, 6, 8, 80⟩,
  ⟨732, 84, 6, 8, 96⟩,
  ⟨732, 128, 8, 8, 48⟩,
  ⟨732, 132, 6, 8, 80⟩,
  ⟨732, 136, 6, 8, 80⟩,
  ⟨732, 144, 6, 8, 80⟩,
  ⟨732, 148, 6, 8, 96⟩,
  ⟨732, 192, 6, 8, 80⟩,
  ⟨732, 196, 6, 10, 96⟩,
  ⟨732, 200, 6, 10, 96⟩,
  ⟨732, 208, 6, 10, 96⟩,
  ⟨732, 212, 6, 10, 102⟩,
  ⟨732, 512, 8, 8, 48⟩,
  ⟨732, 516, 6, 8, 80⟩,
  ⟨732, 520, 6, 8, 80⟩,
  ⟨732, 528, 6, 8, 80⟩,
  ⟨732, 532, 6, 8, 96⟩,
  ⟨732, 576, 6, 8, 80⟩,
  ⟨732, 580, 6, 10, 96⟩,
  ⟨732, 584, 6, 10, 96⟩,
  ⟨732, 592, 6, 10, 96⟩,
  ⟨732, 596, 6, 10, 102⟩,
  ⟨732, 640, 6, 8, 80⟩,
  ⟨732, 644, 6, 10, 96⟩,
  ⟨732, 648, 6, 10, 96⟩,
  ⟨732, 656, 6, 10, 96⟩,
  ⟨732, 660, 6, 10, 102⟩,
  ⟨732, 704, 6, 10, 96⟩,
  ⟨732, 708, 6, 12, 102⟩,
  ⟨732, 712, 4, 12, 100⟩,
  ⟨732, 720, 6, 12, 102⟩,
  ⟨732, 724, 6, 12, 94⟩]

theorem erdos1011PriceS10A6L5StarRange732Keys : erdos1011PriceS10A6L5StarRange732Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange732Domain 732 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange732Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange732Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange732 {R J : Nat}
    (hR : 732 ≤ R ∧ R < 733) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange732Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange732Keys erdos1011PriceS10A6L5StarRange732Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange732
