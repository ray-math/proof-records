import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range301Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range301Table : List Erdos1011PriceWitness := [
  ⟨301, 1, 8, 6, 40⟩,
  ⟨301, 4, 8, 8, 40⟩,
  ⟨301, 5, 8, 8, 64⟩,
  ⟨301, 8, 8, 8, 40⟩,
  ⟨301, 9, 8, 8, 64⟩,
  ⟨301, 32, 8, 6, 40⟩,
  ⟨301, 33, 8, 8, 64⟩,
  ⟨301, 36, 8, 8, 64⟩,
  ⟨301, 37, 8, 8, 72⟩,
  ⟨301, 40, 8, 8, 64⟩,
  ⟨301, 41, 8, 8, 72⟩,
  ⟨301, 256, 8, 8, 40⟩,
  ⟨301, 257, 8, 8, 64⟩,
  ⟨301, 260, 6, 8, 64⟩,
  ⟨301, 261, 6, 8, 70⟩,
  ⟨301, 264, 6, 8, 64⟩,
  ⟨301, 265, 6, 8, 70⟩,
  ⟨301, 288, 8, 8, 64⟩,
  ⟨301, 289, 8, 8, 72⟩,
  ⟨301, 292, 6, 8, 70⟩,
  ⟨301, 293, 6, 8, 64⟩,
  ⟨301, 296, 6, 8, 70⟩,
  ⟨301, 297, 6, 8, 64⟩,
  ⟨302, 2, 8, 8, 40⟩,
  ⟨302, 4, 8, 8, 40⟩,
  ⟨302, 8, 8, 8, 40⟩,
  ⟨302, 10, 8, 8, 64⟩,
  ⟨302, 32, 8, 6, 40⟩,
  ⟨302, 34, 8, 8, 64⟩,
  ⟨302, 36, 8, 8, 64⟩,
  ⟨302, 40, 8, 8, 64⟩,
  ⟨302, 42, 8, 8, 72⟩,
  ⟨302, 256, 8, 8, 40⟩,
  ⟨302, 258, 8, 8, 64⟩,
  ⟨302, 260, 8, 8, 64⟩,
  ⟨302, 264, 8, 8, 64⟩,
  ⟨302, 266, 8, 8, 72⟩,
  ⟨302, 288, 8, 8, 64⟩,
  ⟨302, 290, 8, 8, 72⟩,
  ⟨302, 292, 6, 8, 72⟩,
  ⟨302, 296, 8, 8, 72⟩,
  ⟨302, 298, 8, 8, 64⟩,
  ⟨303, 1, 8, 6, 48⟩,
  ⟨303, 2, 8, 8, 48⟩,
  ⟨303, 4, 8, 8, 48⟩,
  ⟨303, 5, 8, 8, 80⟩,
  ⟨303, 8, 8, 6, 48⟩,
  ⟨303, 9, 8, 8, 80⟩,
  ⟨303, 10, 8, 8, 80⟩,
  ⟨303, 32, 8, 4, 46⟩,
  ⟨303, 33, 8, 6, 80⟩,
  ⟨303, 34, 8, 8, 80⟩,
  ⟨303, 36, 8, 8, 80⟩,
  ⟨303, 37, 6, 8, 96⟩,
  ⟨303, 40, 8, 6, 80⟩,
  ⟨303, 41, 8, 8, 96⟩,
  ⟨303, 42, 6, 8, 96⟩,
  ⟨303, 256, 8, 8, 48⟩,
  ⟨303, 257, 8, 8, 80⟩,
  ⟨303, 258, 6, 8, 76⟩,
  ⟨303, 260, 6, 8, 76⟩,
  ⟨303, 261, 6, 8, 88⟩,
  ⟨303, 264, 8, 8, 80⟩,
  ⟨303, 265, 6, 8, 94⟩,
  ⟨303, 266, 6, 8, 88⟩,
  ⟨303, 288, 8, 8, 80⟩,
  ⟨303, 289, 6, 8, 96⟩,
  ⟨303, 290, 6, 8, 90⟩,
  ⟨303, 292, 6, 8, 90⟩,
  ⟨303, 293, 6, 8, 90⟩,
  ⟨303, 296, 6, 8, 96⟩,
  ⟨303, 297, 6, 8, 96⟩,
  ⟨303, 298, 6, 8, 90⟩,
  ⟨304, 16, 8, 8, 24⟩,
  ⟨304, 32, 8, 8, 24⟩,
  ⟨304, 256, 8, 8, 24⟩,
  ⟨304, 272, 8, 8, 32⟩,
  ⟨304, 288, 8, 8, 32⟩]

theorem erdos1011PriceS10A4L7Range301Keys : erdos1011PriceS10A4L7Range301Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range301Domain 301 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range301Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range301Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range301 {R J : Nat}
    (hR : 301 ≤ R ∧ R < 305) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range301Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range301Keys erdos1011PriceS10A4L7Range301Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range301
