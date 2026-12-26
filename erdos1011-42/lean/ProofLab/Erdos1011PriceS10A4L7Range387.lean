import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range387Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range387Table : List Erdos1011PriceWitness := [
  ⟨387, 1, 8, 8, 32⟩,
  ⟨387, 2, 8, 8, 32⟩,
  ⟨387, 128, 8, 8, 32⟩,
  ⟨387, 129, 8, 8, 48⟩,
  ⟨387, 130, 8, 8, 48⟩,
  ⟨387, 256, 8, 8, 32⟩,
  ⟨387, 257, 8, 8, 48⟩,
  ⟨387, 258, 8, 8, 48⟩,
  ⟨387, 384, 8, 8, 48⟩,
  ⟨387, 385, 6, 8, 48⟩,
  ⟨387, 386, 6, 8, 48⟩,
  ⟨388, 4, 8, 8, 24⟩,
  ⟨388, 128, 8, 8, 24⟩,
  ⟨388, 132, 8, 8, 32⟩,
  ⟨388, 256, 8, 8, 24⟩,
  ⟨388, 260, 8, 8, 32⟩,
  ⟨388, 384, 8, 8, 32⟩,
  ⟨388, 388, 0, 8, 24⟩,
  ⟨389, 1, 8, 6, 32⟩,
  ⟨389, 4, 8, 6, 32⟩,
  ⟨389, 5, 8, 8, 48⟩,
  ⟨389, 128, 8, 8, 32⟩,
  ⟨389, 129, 8, 8, 48⟩,
  ⟨389, 132, 8, 8, 48⟩,
  ⟨389, 133, 8, 8, 48⟩,
  ⟨389, 256, 8, 8, 32⟩,
  ⟨389, 257, 8, 8, 48⟩,
  ⟨389, 260, 8, 8, 48⟩,
  ⟨389, 261, 8, 8, 48⟩,
  ⟨389, 384, 6, 8, 44⟩,
  ⟨389, 385, 6, 8, 44⟩,
  ⟨389, 388, 6, 8, 44⟩,
  ⟨389, 389, 0, 8, 32⟩,
  ⟨390, 2, 8, 8, 32⟩,
  ⟨390, 4, 8, 8, 32⟩,
  ⟨390, 128, 8, 8, 32⟩,
  ⟨390, 130, 8, 8, 48⟩,
  ⟨390, 132, 8, 8, 48⟩,
  ⟨390, 256, 8, 8, 32⟩,
  ⟨390, 258, 8, 8, 48⟩,
  ⟨390, 260, 8, 8, 48⟩,
  ⟨390, 384, 8, 8, 48⟩,
  ⟨390, 386, 6, 8, 48⟩,
  ⟨390, 388, 6, 8, 48⟩,
  ⟨391, 1, 8, 6, 40⟩,
  ⟨391, 2, 8, 8, 40⟩,
  ⟨391, 4, 8, 6, 40⟩,
  ⟨391, 5, 8, 8, 64⟩,
  ⟨391, 128, 8, 8, 40⟩,
  ⟨391, 129, 8, 8, 64⟩,
  ⟨391, 130, 6, 8, 62⟩,
  ⟨391, 132, 8, 8, 64⟩,
  ⟨391, 133, 6, 8, 72⟩,
  ⟨391, 256, 8, 8, 40⟩,
  ⟨391, 257, 8, 8, 64⟩,
  ⟨391, 258, 6, 8, 62⟩,
  ⟨391, 260, 8, 8, 64⟩,
  ⟨391, 261, 6, 8, 72⟩,
  ⟨391, 384, 6, 8, 62⟩,
  ⟨391, 385, 6, 8, 68⟩,
  ⟨391, 386, 6, 8, 64⟩,
  ⟨391, 388, 6, 8, 68⟩,
  ⟨391, 389, 6, 8, 62⟩,
  ⟨392, 8, 8, 8, 24⟩,
  ⟨392, 128, 8, 8, 24⟩,
  ⟨392, 136, 8, 8, 32⟩,
  ⟨392, 256, 8, 8, 24⟩,
  ⟨392, 264, 8, 8, 32⟩,
  ⟨392, 384, 8, 8, 32⟩,
  ⟨392, 392, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L7Range387Keys : erdos1011PriceS10A4L7Range387Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range387Domain 387 6 := by decide +kernel

theorem erdos1011PriceS10A4L7Range387Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range387Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range387 {R J : Nat}
    (hR : 387 ≤ R ∧ R < 393) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range387Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range387Keys erdos1011PriceS10A4L7Range387Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range387
