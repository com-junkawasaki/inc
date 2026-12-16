import type {
  ActionDefinition,
  ActionMetadata,
  ActionParam,
  ActionReturnTypeForOptions,
  ApplyActionOptions,
  ApplyBatchActionOptions,
} from '@osdk/client';
import { $osdkMetadata } from '../../OntologyMetadata.js';

export namespace validateTranslationHypotheses {
  // Represents the definition of the parameters for the action
  export type ParamsDefinition = {
    canonicalTargetId: {
      displayName: 'CanonicalTargetId';
      multiplicity: false;
      nullable: true;
      type: 'string';
    };
    createdAt: {
      displayName: 'CreatedAt';
      multiplicity: false;
      nullable: false;
      type: 'timestamp';
    };
    egressPermitted: {
      displayName: 'EgressPermitted';
      multiplicity: false;
      nullable: false;
      type: 'boolean';
    };
    executionMode: {
      displayName: 'ExecutionMode';
      multiplicity: false;
      nullable: false;
      type: 'string';
    };
    governanceStatus: {
      displayName: 'GovernanceStatus';
      multiplicity: false;
      nullable: false;
      type: 'string';
    };
    hypothesisCount: {
      displayName: 'HypothesisCount';
      multiplicity: false;
      nullable: true;
      type: 'integer';
    };
    ontologyVerificationState: {
      displayName: 'OntologyVerificationState';
      multiplicity: false;
      nullable: true;
      type: 'string';
    };
    preservesIncidence: {
      displayName: 'PreservesIncidence';
      multiplicity: false;
      nullable: false;
      type: 'boolean';
    };
    preservesResonance: {
      displayName: 'PreservesResonance';
      multiplicity: false;
      nullable: true;
      type: 'boolean';
    };
    repositoryAnchorId: {
      displayName: 'RepositoryAnchorId';
      multiplicity: false;
      nullable: true;
      type: 'string';
    };
    sourceStructure: {
      displayName: 'SourceStructure';
      multiplicity: false;
      nullable: false;
      type: 'string';
    };
    targetStructure: {
      displayName: 'TargetStructure';
      multiplicity: false;
      nullable: false;
      type: 'string';
    };
    translationId: {
      displayName: 'TranslationId';
      multiplicity: false;
      nullable: false;
      type: 'string';
    };
    updatedAt: {
      displayName: 'UpdatedAt';
      multiplicity: false;
      nullable: true;
      type: 'timestamp';
    };
    validationDigest: {
      displayName: 'ValidationDigest';
      multiplicity: false;
      nullable: false;
      type: 'string';
    };
  };

  /**
   * Checks whether all explicit hypotheses for a translation preservation/reflection are discharged.
   */
  export interface Params {
    readonly canonicalTargetId?: ActionParam.PrimitiveType<'string'> | null;

    readonly createdAt: ActionParam.PrimitiveType<'timestamp'>;

    readonly egressPermitted: ActionParam.PrimitiveType<'boolean'>;

    readonly executionMode: ActionParam.PrimitiveType<'string'>;

    readonly governanceStatus: ActionParam.PrimitiveType<'string'>;

    readonly hypothesisCount?: ActionParam.PrimitiveType<'integer'> | null;

    readonly ontologyVerificationState?: ActionParam.PrimitiveType<'string'> | null;

    readonly preservesIncidence: ActionParam.PrimitiveType<'boolean'>;

    readonly preservesResonance?: ActionParam.PrimitiveType<'boolean'> | null;

    readonly repositoryAnchorId?: ActionParam.PrimitiveType<'string'> | null;

    readonly sourceStructure: ActionParam.PrimitiveType<'string'>;

    readonly targetStructure: ActionParam.PrimitiveType<'string'>;

    readonly translationId: ActionParam.PrimitiveType<'string'>;

    readonly updatedAt?: ActionParam.PrimitiveType<'timestamp'> | null;

    readonly validationDigest: ActionParam.PrimitiveType<'string'>;
  }

  // Represents a fqn of the action
  export interface Signatures {
    /**
     * Checks whether all explicit hypotheses for a translation preservation/reflection are discharged.
     */
    applyAction<OP extends ApplyActionOptions>(
      args: validateTranslationHypotheses.Params,
      options?: OP,
    ): Promise<ActionReturnTypeForOptions<OP>>;

    batchApplyAction<OP extends ApplyBatchActionOptions>(
      args: ReadonlyArray<validateTranslationHypotheses.Params>,
      options?: OP,
    ): Promise<ActionReturnTypeForOptions<OP>>;
  }
}

/**
 * Checks whether all explicit hypotheses for a translation preservation/reflection are discharged.
 *
 * **Note on null values:** _For optional parameters, explicitly providing a null value instead of undefined
 * can change the behavior of the applied action. If prefills are configured, null prevents them
 * from being applied. If a parameter modifies an object's property, null will clear the data from
 * the object, whereas undefined would not modify that property._
 * @param {ActionParam.PrimitiveType<"string">} [canonicalTargetId]
 * @param {ActionParam.PrimitiveType<"timestamp">} createdAt
 * @param {ActionParam.PrimitiveType<"boolean">} egressPermitted
 * @param {ActionParam.PrimitiveType<"string">} executionMode
 * @param {ActionParam.PrimitiveType<"string">} governanceStatus
 * @param {ActionParam.PrimitiveType<"integer">} [hypothesisCount]
 * @param {ActionParam.PrimitiveType<"string">} [ontologyVerificationState]
 * @param {ActionParam.PrimitiveType<"boolean">} preservesIncidence
 * @param {ActionParam.PrimitiveType<"boolean">} [preservesResonance]
 * @param {ActionParam.PrimitiveType<"string">} [repositoryAnchorId]
 * @param {ActionParam.PrimitiveType<"string">} sourceStructure
 * @param {ActionParam.PrimitiveType<"string">} targetStructure
 * @param {ActionParam.PrimitiveType<"string">} translationId
 * @param {ActionParam.PrimitiveType<"timestamp">} [updatedAt]
 * @param {ActionParam.PrimitiveType<"string">} validationDigest
 */
export interface validateTranslationHypotheses extends ActionDefinition<validateTranslationHypotheses.Signatures> {
  __DefinitionMetadata?: {
    apiName: 'validateTranslationHypotheses';
    description: 'Checks whether all explicit hypotheses for a translation preservation/reflection are discharged.';
    displayName: 'Validate Translation Hypotheses';
    modifiedEntities: {
      TranslationPreservation: {
        created: true;
        modified: false;
      };
    };
    parameters: validateTranslationHypotheses.ParamsDefinition;
    rid: 'ri.action.validate-translation-hypotheses';
    status: 'ACTIVE';
    type: 'action';
    unsanitizedApiName: 'validate-translation-hypotheses';

    signatures: validateTranslationHypotheses.Signatures;
  };
  apiName: 'validateTranslationHypotheses';
  type: 'action';
  unsanitizedApiName: 'validate-translation-hypotheses';
  osdkMetadata: typeof $osdkMetadata;
}

export const validateTranslationHypotheses: validateTranslationHypotheses = {
  apiName: 'validateTranslationHypotheses',
  type: 'action',
  unsanitizedApiName: 'validate-translation-hypotheses',
  osdkMetadata: $osdkMetadata,
};
