import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range314Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range314Table : List Erdos1011PriceWitness := [
  ⟨314, 2, 8, 6, 40⟩,
  ⟨314, 8, 8, 8, 40⟩,
  ⟨314, 10, 8, 8, 64⟩,
  ⟨314, 16, 8, 8, 40⟩,
  ⟨314, 18, 8, 8, 64⟩,
  ⟨314, 32, 8, 8, 40⟩,
  ⟨314, 34, 8, 8, 64⟩,
  ⟨314, 40, 8, 8, 64⟩,
  ⟨314, 42, 8, 8, 72⟩,
  ⟨314, 256, 8, 8, 40⟩,
  ⟨314, 258, 8, 8, 64⟩,
  ⟨314, 264, 8, 8, 64⟩,
  ⟨314, 266, 8, 8, 72⟩,
  ⟨314, 272, 8, 8, 64⟩,
  ⟨314, 274, 6, 8, 72⟩,
  ⟨314, 288, 8, 8, 64⟩,
  ⟨314, 290, 8, 8, 72⟩,
  ⟨314, 296, 8, 8, 72⟩,
  ⟨314, 298, 8, 8, 64⟩,
  ⟨315, 1, 8, 6, 48⟩,
  ⟨315, 2, 8, 6, 48⟩,
  ⟨315, 8, 8, 6, 48⟩,
  ⟨315, 9, 8, 8, 80⟩,
  ⟨315, 10, 8, 8, 80⟩,
  ⟨315, 16, 8, 8, 48⟩,
  ⟨315, 17, 6, 8, 78⟩,
  ⟨315, 18, 6, 8, 78⟩,
  ⟨315, 32, 8, 6, 48⟩,
  ⟨315, 33, 8, 8, 80⟩,
  ⟨315, 34, 8, 8, 80⟩,
  ⟨315, 40, 8, 8, 80⟩,
  ⟨315, 41, 6, 8, 96⟩,
  ⟨315, 42, 6, 8, 96⟩,
  ⟨315, 256, 8, 8, 48⟩,
  ⟨315, 257, 6, 8, 78⟩,
  ⟨315, 258, 6, 8, 78⟩,
  ⟨315, 264, 6, 8, 78⟩,
  ⟨315, 265, 6, 8, 90⟩,
  ⟨315, 266, 6, 8, 90⟩,
  ⟨315, 272, 6, 8, 72⟩,
  ⟨315, 273, 6, 8, 84⟩,
  ⟨315, 274, 6, 8, 84⟩,
  ⟨315, 288, 6, 8, 78⟩,
  ⟨315, 289, 6, 8, 90⟩,
  ⟨315, 290, 6, 8, 90⟩,
  ⟨315, 296, 6, 8, 90⟩,
  ⟨315, 297, 6, 8, 90⟩,
  ⟨315, 298, 6, 8, 90⟩,
  ⟨316, 4, 8, 8, 40⟩,
  ⟨316, 8, 8, 8, 40⟩,
  ⟨316, 16, 8, 8, 40⟩,
  ⟨316, 20, 8, 8, 64⟩,
  ⟨316, 32, 8, 8, 40⟩,
  ⟨316, 36, 8, 8, 64⟩,
  ⟨316, 40, 8, 8, 64⟩,
  ⟨316, 256, 8, 8, 40⟩,
  ⟨316, 260, 8, 8, 64⟩,
  ⟨316, 264, 8, 8, 64⟩,
  ⟨316, 272, 8, 8, 64⟩,
  ⟨316, 276, 8, 8, 72⟩,
  ⟨316, 288, 8, 8, 64⟩,
  ⟨316, 292, 8, 8, 72⟩,
  ⟨316, 296, 8, 8, 72⟩]

theorem erdos1011PriceS10A4L7Range314Keys : erdos1011PriceS10A4L7Range314Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range314Domain 314 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range314Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range314Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range314 {R J : Nat}
    (hR : 314 ≤ R ∧ R < 317) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range314Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range314Keys erdos1011PriceS10A4L7Range314Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range314
